import Miri.Interpreter.Call

/-! Regression tests verifying that `Call.initFnCallStep` cleans up
`request.tempAllocs` when `h.instanceKind` fails after argument evaluation has
allocated temporary stack slots (e.g., under `deinitMovedPlace := true`). -/
namespace MiriTests.Regression.CallTempAllocsCleanup

open Miri.ABI Miri.Interpreter Miri.Memory Miri.MIR

private def assertTrue (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private structure TestState where
  nextTempOffset : Nat := 100
  allocated : Array (Pointer (Option Nat)) := #[]
  live : Array (Pointer (Option Nat)) := #[]
  deallocAttempted : Array (Pointer (Option Nat)) := #[]
  deallocated : Array (Pointer (Option Nat)) := #[]
  deinitCalled : Array (Pointer (Option Nat)) := #[]
  deriving Repr

private def sizedLayout (ty : TyId) : LocalLayout :=
  ⟨ty, {
    fields := .Primitive
    variants := .Single 0
    backendRepr := .Memory (sized := true)
    largestNiche := none
    uninhabited := false
    align := .new Align.ONE
    size := Size.ofBytes 4
    maxReprAlign := none
    unadjustedAbiAlign := Align.ONE
    reprC := false
    randomizationSeed := 0 }⟩

private def mkPtr (n : Nat) : Pointer (Option Nat) :=
  ⟨Size.ofBytes n.toUInt64, some n⟩

private def mkMPlace (n : Nat) (ty : TyId) : MPlaceTy Nat :=
  ⟨⟨mkPtr n, .none, none⟩, sizedLayout ty⟩

private def dummyBody : Body := ⟨.Built, 0, none, #[0], #[]⟩
private def dummyIdentity : LocalsIdentity := (LocalsIdentitySupply.allocate ⟨0⟩).2

private def dummyFrame : Frame Nat LocalLayout Unit where
  body := dummyBody
  bodyIdentity := BodyIdentity.ofCanonicalIndex 0
  functionInstance := 0
  extra := ()
  returnContinuation := .stop true
  returnPlace := .memory (mkMPlace 0 0)
  localsIdentity := dummyIdentity
  locals := #[]
  vaList := #[]
  trackCallerArg := none
  location := .mir ⟨0, 0⟩

private def baseHooks
    (instanceKindFn : CallInstance → CallM TestState CallInstanceKind)
    (deallocFailOn : Pointer (Option Nat) → Option StepError := fun _ => none)
    (resolveVirtualFn : CallInstance → DefId → Nat → Unit → Array (FnArg Nat) →
      CallM TestState (CallInstance × Unit × Array (FnArg Nat)) :=
      fun _ _ _ _ _ => throw (.unsupported "unused resolveVirtual")) :
    CallHooks Nat TestState Unit Unit Unit Unit Unit Unit where
  debugAssertions := false
  getFrame := pure dummyFrame
  setFrame := fun _ => pure ()
  frameIndex := pure 0
  stackIsEmpty := pure false
  evalOperand := fun _ op => match op with
    | .Copy p =>
      -- Local 0 is the FnPtr callee; local 2 is an indirect copy argument.
      if p.localId == 0 then
        pure ⟨.immediate .uninit, sizedLayout 10⟩
      else
        pure ⟨.indirect (mkMPlace (10 + p.localId) 2).mplace, sizedLayout 2⟩
    | _ => throw (.unsupported "unexpected evalOperand")
  evalPlace := fun _ place _ =>
    pure (.memory (mkMPlace (10 + place.localId) 1))
  placeToOp := fun _ place => match place with
    | .memory mp => pure ⟨.indirect mp.mplace, mp.layout⟩
    | .frameLocal .. => throw (.unsupported "unexpected frameLocal")
  forceAllocation := fun _ place => match place with
    | .memory mp => pure mp
    | .frameLocal .. => throw (.unsupported "unexpected frameLocal")
  functionSignature := fun _ _ => pure (2, ())
  functionKind := fun _ => pure .FnPtr
  readPointer := fun _ _ => pure (mkPtr 999)
  getPtrFn := fun _ _ => pure (.Instance 42)
  resolve := fun _ _ _ => throw (.unsupported "unused resolve")
  fnAbiOfFnPtr := fun _ _ _ => pure ()
  fnAbiOfInstance := fun _ _ _ => throw (.unsupported "unused fnAbiOfInstance")
  instanceKind := instanceKindFn
  instanceArgs := fun _ => pure #[]
  itemInstance := fun _ _ => pure 0
  requiresCallerLocation := fun _ => pure false
  callerLocation := pure ⟨0⟩
  abiCanUnwind := fun _ => false
  abiVariadic := fun _ => false
  abiFixedCount := fun _ => 0
  abiArgs := fun _ => #[]
  abiReturn := fun _ => ()
  sameConvention := fun _ _ => true
  isRustCall := fun _ => false
  rustAbi := ()
  argLayout := fun _ => sizedLayout 0
  argIsIgnore := fun _ => false
  isOneZst := fun _ => false
  checkArgumentCompat := fun _ _ _ => pure true
  checkTargetFeatures := fun _ _ => pure ()
  tupleFields := fun _ => pure #[]
  projectFnArg := fun _ arg _ => pure arg
  localLayout := fun _ _ => pure (sizedLayout 0)
  localSpan := fun _ _ => pure ⟨0⟩
  storageLiveDyn := fun _ _ _ => pure ()
  copyAllowTransmute := fun _ _ _ => pure ()
  protectArgument := fun _ _ => pure ()
  withRetagMode := fun _ _ action => action
  nonCapturingClosure := fun _ _ _ => pure false
  allocateStack := fun _ layout => do
    let st ← get
    let ptr := mkPtr st.nextTempOffset
    set { st with
      nextTempOffset := st.nextTempOffset + 1
      allocated := st.allocated.push ptr
      live := st.live.push ptr }
    pure ⟨⟨ptr, .none, none⟩, layout⟩
  copyToMemory := fun _ _ _ => pure ()
  vaListPtr := fun _ _ => pure (mkPtr 0)
  writeZeroBytes := fun _ _ _ => pure ()
  vaListKeyField := fun _ mp => pure mp
  writePointerToMemory := fun _ _ _ => pure ()
  pushRaw := fun _ _ _ _ _ => pure ()
  pushDone := fun _ => pure ()
  popRaw := fun _ => pure dummyFrame
  cleanup := fun _ _ _ => pure .normal
  afterFrameInit := fun _ => pure ()
  callExtra := fun _ _ _ _ _ _ _ => pure ()
  callIntrinsic := fun _ _ _ _ _ _ => pure none
  callLlvmIntrinsic := fun _ _ _ _ _ => pure ()
  findMirOrEvalFn := fun _ _ _ _ _ _ _ => pure none
  resolveVirtual := fun _ => resolveVirtualFn
  isDynamic := fun _ => pure false
  unpackDynForDrop := fun _ mp => pure mp
  resolveDropGlue := fun _ _ => pure 0
  mplaceToMutRef := fun _ mp => pure ⟨.indirect mp.mplace, mp.layout⟩
  fakeUnitReturn := fun _ => pure (.memory (mkMPlace 0 0))
  deinitMovedPlace := true
  deinitInPlaceArgument := fun _ mp =>
    modify fun st => { st with deinitCalled := st.deinitCalled.push mp.mplace.ptr }
  markInPlaceMovedUninit := fun _ _ => pure ()
  restoreInPlaceMovedBytes := fun _ _ _ => pure ()
  copyRawMPlace := fun _ _ _ => pure ()
  isForeignItem := fun _ => pure false
  deallocateStack := fun _ ptr => do
    modify fun st => { st with
      deallocAttempted := st.deallocAttempted.push ptr }
    if let some err := deallocFailOn ptr then
      throw err
    modify fun st => { st with
      deallocated := st.deallocated.push ptr
      live := st.live.filter (· != ptr) }

private def checkEvalCallTerminatorInstanceKindError : IO Unit := do
  let expectedErr : StepError := .invalidProgram "missing instance kind"
  let h := baseHooks (fun _ => throw expectedErr)
  let source : SourceInfo := ⟨⟨0⟩, 0⟩
  let term : Terminator := ⟨source, .Call
    (.Copy ⟨0, #[]⟩)
    #[⟨⟨0⟩, .Move ⟨1, #[]⟩⟩, ⟨⟨0⟩, .Copy ⟨2, #[]⟩⟩]
    ⟨3, #[]⟩
    (some 1)
    .Continue
    .Normal
    ⟨0⟩⟩
  let (st, res) := Call.run (Call.evalCallTerminator h () 4 term) {}
  assertTrue (res == .error expectedErr)
    s!"expected instanceKind error, got {reprStr res}"
  assertTrue (st.allocated.size == 2)
    s!"expected 2 temporary argument allocations, got {st.allocated.size}"
  assertTrue (st.deallocated == st.allocated)
    s!"expected all tempAllocs to be deallocated on instanceKind failure: allocated={reprStr st.allocated}, deallocated={reprStr st.deallocated}"
  assertTrue st.live.isEmpty
    s!"expected zero leaked tempAllocs, still live: {reprStr st.live}"

private def checkDirectInitFnCallStepPreservesErrorOnDeallocFailure : IO Unit := do
  let expectedErr : StepError := .unsupported "instanceKind lookup failed"
  let secondaryErr : StepError := .invalidProgram "secondary dealloc failure on ptrA"
  let ptrA := mkPtr 201
  let ptrB := mkPtr 202
  let h := baseHooks (fun _ => throw expectedErr)
    (deallocFailOn := fun ptr => if ptr == ptrA then some secondaryErr else none)
  let req : CallRequest Nat Unit Unit Unit := {
    callee := .Instance 99
    callerAbi := ()
    callerFnAbi := some ()
    args := #[]
    withCallerLocation := false
    destination := .memory (mkMPlace 0 0)
    target := some 1
    unwind := .Continue
    tempAllocs := #[ptrA, ptrB] }
  let init : TestState := { allocated := #[ptrA, ptrB], live := #[ptrA, ptrB] }
  let (st, res) := Call.run (Call.initFnCallStep h () req) init
  match res with
  | .error err =>
    assertTrue (err == expectedErr)
      s!"expected original instanceKind error to be preserved, got {reprStr err}"
  | .ok _ =>
    throw (IO.userError "expected instanceKind error, got ok")
  assertTrue (st.deallocAttempted == #[ptrA, ptrB])
    s!"expected cleanupTempArgsOnError to attempt all slots #[ptrA, ptrB], got {reprStr st.deallocAttempted}"
  assertTrue (st.deallocated == #[ptrB] && st.live == #[ptrA])
    s!"expected ptrB to be freed after ptrA failed: deallocated={reprStr st.deallocated}, live={reprStr st.live}"

private def checkDeallocateTempArgsAttemptsAllOnFirstFailure : IO Unit := do
  let firstErr : StepError := .invalidProgram "first slot dealloc failed"
  let secondErr : StepError := .invalidProgram "second slot dealloc failed"
  let ptrA := mkPtr 401
  let ptrB := mkPtr 402
  -- Subcase 1: first slot fails, second slot succeeds.
  let h1 := baseHooks (fun _ => throw (.unsupported "unused"))
    (deallocFailOn := fun ptr => if ptr == ptrA then some firstErr else none)
  let init : TestState := { allocated := #[ptrA, ptrB], live := #[ptrA, ptrB] }
  let (st1, res1) := Call.run (Call.deallocateTempArgs h1 () #[ptrA, ptrB]) init
  assertTrue (res1 == .error firstErr)
    s!"expected first dealloc error to be returned, got {reprStr res1}"
  assertTrue (st1.deallocAttempted == #[ptrA, ptrB])
    s!"expected both slots to be attempted, got {reprStr st1.deallocAttempted}"
  assertTrue (st1.deallocated == #[ptrB] && st1.live == #[ptrA])
    s!"expected ptrB to be freed despite ptrA failure: deallocated={reprStr st1.deallocated}, live={reprStr st1.live}"
  -- Subcase 2: both slots fail; both are attempted and first error is preserved.
  let h2 := baseHooks (fun _ => throw (.unsupported "unused"))
    (deallocFailOn := fun ptr =>
      if ptr == ptrA then some firstErr
      else if ptr == ptrB then some secondErr
      else none)
  let (st2, res2) := Call.run (Call.deallocateTempArgs h2 () #[ptrA, ptrB]) init
  assertTrue (res2 == .error firstErr)
    s!"expected first dealloc error to be preserved when both fail, got {reprStr res2}"
  assertTrue (st2.deallocAttempted == #[ptrA, ptrB])
    s!"expected both slots to be attempted when both fail, got {reprStr st2.deallocAttempted}"
  assertTrue (st2.deallocated.isEmpty && st2.live == #[ptrA, ptrB])
    s!"expected neither slot marked freed when both fail: deallocated={reprStr st2.deallocated}, live={reprStr st2.live}"

private def checkVirtualDispatchThenInstanceKindFailure : IO Unit := do
  let expectedErr : StepError := .invalidProgram "resolved concrete instance missing kind"
  let h := baseHooks
    (instanceKindFn := fun inst =>
      if inst == 7 then pure (.Virtual 0 0) else throw expectedErr)
    (resolveVirtualFn := fun _ _ _ abi args => pure (8, abi, args))
  let ptrV := mkPtr 301
  let receiver := mkMPlace 50 1
  let req : CallRequest Nat Unit Unit Unit := {
    callee := .Instance 7
    callerAbi := ()
    callerFnAbi := some ()
    args := #[.InPlace receiver (some ⟨.indirect (mkMPlace 301 1).mplace, sizedLayout 1⟩)]
    withCallerLocation := false
    destination := .memory (mkMPlace 0 0)
    target := some 1
    unwind := .Continue
    tempAllocs := #[ptrV] }
  let init : TestState := { allocated := #[ptrV], live := #[ptrV] }
  let (st, res) := Call.run (Call.initFnCall h () 4 req) init
  assertTrue (res == .error expectedErr)
    s!"expected post-virtual instanceKind error, got {reprStr res}"
  assertTrue (st.deallocated == #[ptrV] && st.live.isEmpty)
    s!"expected ptrV to be deallocated on second-step instanceKind failure: deallocated={reprStr st.deallocated}, live={reprStr st.live}"

def runChecks : IO Unit := do
  checkEvalCallTerminatorInstanceKindError
  checkDirectInitFnCallStepPreservesErrorOnDeallocFailure
  checkDeallocateTempArgsAttemptsAllOnFirstFailure
  checkVirtualDispatchThenInstanceKindFailure
  IO.println "Call tempAllocs cleanup on instanceKind error: PASS"

end MiriTests.Regression.CallTempAllocsCleanup

def main : IO Unit :=
  MiriTests.Regression.CallTempAllocsCleanup.runChecks
