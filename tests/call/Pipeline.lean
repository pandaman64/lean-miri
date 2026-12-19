import Miri.Interpreter.Call
open Miri Miri.ABI Miri.Memory Miri.Interpreter
namespace CallTests

def layout : LocalLayout := ⟨0, {
  fields := .Primitive, variants := .Single 0, backendRepr := .Memory (sized := true),
  largestNiche := none, uninhabited := false, align := .new Align.ONE,
  size := Size.ZERO, maxReprAlign := none, unadjustedAbiAlign := Align.ONE,
  reprC := false, randomizationSeed := 0 }⟩
def op : OpTy Unit := ⟨.immediate .uninit, layout⟩
def mplace : MPlaceTy Unit := ⟨⟨⟨Size.ZERO, some ()⟩, .none, none⟩, layout⟩
def fixtureIdentity : LocalsIdentity := (LocalsIdentitySupply.allocate ⟨0⟩).2
def runtimePlace : RuntimeStackPlace Unit := .frameLocal 0 0 none layout fixtureIdentity
def body : MIR.Body := ⟨.Built, 1, none, #[0, 0], #[]⟩
def fixtureBodies : Array MIR.Body := #[body, { body with spreadArgument := some 1 }]
def loaded (key : Fin fixtureBodies.size) : LoadedBody :=
  ⟨BodyIdentity.ofCanonicalIndex key.val, fixtureBodies[key]⟩
def frame : Frame Unit LocalLayout Unit := Frame.create (loaded ⟨0, by decide⟩) 0 () (.stop true) runtimePlace ⟨0⟩ fixtureIdentity
structure TestAbi where
  args : Array LocalLayout
  ret : LocalLayout
  canUnwind : Bool
  variadic : Bool
  fixed : Nat
structure State where
  frame : Frame Unit LocalLayout Unit := frame
  trace : List String := []
  index : Nat := 0
  empty : Bool := false
  localsSupply : LocalsIdentitySupply := ⟨1⟩

def log (name : String) (value : A) : CallM State A := do
  modify fun s => { s with trace := s.trace ++ [name] }
  pure value
def blocked (name : String) : CallM State A := do
  let _ ← log name ()
  throw (.unsupported name)
abbrev Hooks := CallHooks Unit State Unit Unit Unit Bool TestAbi LocalLayout

def hooks : Hooks := {
  debugAssertions := false
  getFrame := return (← get).frame
  setFrame := fun f => modify fun s => { s with frame := f }
  frameIndex := return (← get).index
  stackIsEmpty := return (← get).empty
  evalOperand := fun _ _ => log "operand" op
  evalPlace := fun _ _ skip => log s!"place:{skip}" runtimePlace
  placeToOp := fun _ _ => log "placeToOp" op
  forceAllocation := fun _ _ => log "forceAllocation" mplace
  functionSignature := fun _ _ => log "signature" (1, false)
  functionKind := fun _ => log "functionKind" (.FnDef 0 #[])
  readPointer := fun _ _ => blocked "readPointer"
  getPtrFn := fun _ _ => blocked "getPtrFn"
  resolve := fun _ _ _ => log "resolve" 0
  fnAbiOfFnPtr := fun _ _ _ => blocked "fnAbiOfFnPtr"
  fnAbiOfInstance := fun _ _ _ => log "fnAbi" ⟨#[layout], layout, true, false, 1⟩
  instanceKind := fun id =>
    match id with
    | 0 => pure (.Item 0)
    | 2 => pure (.Intrinsic 0)
    | 3 => pure (.LlvmIntrinsic 0)
    | 4 => pure (.Virtual 0 3)
    | 5 => pure (.Shim (.DropGlue 0 (some 0)))
    | 6 => pure (.Virtual 0 0)
    | _ => throw (.invalidProgram "fixture instance ID missing")
  instanceArgs := fun _ => pure #[]
  itemInstance := fun definition args => do
    unless definition == 0 && args.isEmpty do throw (.invalidProgram "fixture Item identity missing")
    pure 0
  requiresCallerLocation := fun _ => log "requiresLocation" false
  callerLocation := blocked "callerLocation"
  abiCanUnwind := (·.canUnwind)
  abiVariadic := (·.variadic)
  abiFixedCount := (·.fixed)
  abiArgs := (·.args)
  abiReturn := (·.ret)
  sameConvention := fun _ _ => true
  isRustCall := id
  rustAbi := false
  argLayout := id
  argIsIgnore := fun _ => true
  isOneZst := fun _ => true
  checkArgumentCompat := fun _ _ _ => log "compat" true
  checkTargetFeatures := fun _ _ => log "targetFeatures" ()
  tupleFields := fun _ => log "tupleFields" #[0]
  projectFnArg := fun _ arg _ => log "projectField" arg
  localLayout := fun _ _ => log "localLayout" layout
  localSpan := fun _ _ => pure ⟨0⟩
  storageLiveDyn := fun _ _ _ => log "storageLive" ()
  copyAllowTransmute := fun _ _ _ => log "copy" ()
  protectArgument := fun _ _ => log "protect" ()
  withRetagMode := fun _ mode action => do
    let _ ← log s!"retag:{reprStr mode}" ()
    let result ← action
    let _ ← log "restoreRetag" ()
    pure result
  nonCapturingClosure := fun _ _ _ => log "nonCapturing" false
  allocateStack := fun _ _ => blocked "allocateStack"
  copyToMemory := fun _ _ _ => blocked "copyToMemory"
  vaListPtr := fun _ _ => blocked "vaListPtr"
  writeZeroBytes := fun _ _ _ => blocked "writeZeroBytes"
  vaListKeyField := fun _ _ => blocked "vaListKeyField"
  writePointerToMemory := fun _ _ _ => blocked "writePointerToMemory"
  pushRaw := fun _ inst b dest cont => do
    let _ ← log "pushRaw" ()
    modify fun s =>
      let (supply, identity) := s.localsSupply.allocate
      { s with
        frame := Frame.create b inst () cont dest ⟨0⟩ identity
        index := s.index + 1
        localsSupply := supply }
  pushDone := fun _ => log "pushDone" ()
  popRaw := fun _ => do
    let _ ← log "popRaw" ()
    let s ← get
    modify fun s => { s with index := s.index - 1 }
    pure s.frame
  cleanup := fun _ _ _ => log "cleanup" .normal
  afterFrameInit := fun _ => log "afterFrameInit" ()
  callExtra := fun _ _ _ _ _ _ _ => blocked "callExtra"
  callIntrinsic := fun _ _ _ _ _ _ => blocked "callIntrinsic"
  callLlvmIntrinsic := fun _ _ _ _ _ => blocked "callLlvmIntrinsic"
  findMirOrEvalFn := fun _ inst _ _ _ _ _ => log "findMir" (some (loaded ⟨0, by decide⟩, inst))
  resolveVirtual := fun _ _ _ _ _ _ => blocked "resolveVirtual"
  isDynamic := fun _ => blocked "isDynamic"
  unpackDynForDrop := fun _ _ => blocked "unpackDynForDrop"
  resolveDropGlue := fun _ _ => blocked "resolveDropGlue"
  mplaceToMutRef := fun _ _ => blocked "mplaceToMutRef"
  fakeUnitReturn := fun _ => blocked "fakeUnitReturn" }
end CallTests
open CallTests
open Miri.Interpreter

def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

example : (CallShimKind.ClosureOnce 7 9 true).defId = 7 := rfl
example : (CallShimKind.ConstructCoroutineInClosure 11 true).defId = 11 := rfl
example : (CallInstanceKind.Shim (.DropGlue 13 (some 15))).defId = 13 := rfl
example : (CallInstanceKind.Virtual 17 19).defId = 17 := rfl

def main : IO Unit := do
  -- Compare source's four Move-disjoint paths and ordinary copy.
  for disjoint in [false, true] do
    for indirect in [false, true] do
      let h := { hooks with
        placeToOp := fun _ _ => log "placeToOp"
          (if indirect then ⟨.indirect mplace.mplace, layout⟩ else op) }
      let (state, result) := Call.run (Call.evalFnCallArgument h () (.Move ⟨1, #[]⟩) disjoint) {}
      let .ok arg := result | throw (IO.userError "argument evaluation")
      let inPlace := match arg with | .InPlace _ => true | _ => false
      IO.println s!"A {disjoint} {indirect} {inPlace} {String.intercalate "," state.trace}"
  let (state, result) := Call.run (Call.evalFnCallArgument hooks () (.Copy ⟨1, #[]⟩) false) {}
  check result.isOk "copy"
  IO.println s!"C {String.intercalate "," state.trace}"
  for a in [:3] do
    for b in [:3] do
      for indirect in [false, true] do
        let arg : Miri.MIR.SpannedOperand := ⟨⟨0⟩, .Move ⟨a, if indirect then #[.Deref] else #[]⟩⟩
        IO.println s!"D {a} {b} {indirect} {Call.moveDefinitelyDisjoint #[arg] ⟨b, #[]⟩}"
  let (state, result) := Call.run (Call.passArgument hooks () (.InPlace mplace) layout layout 0 ⟨1, #[]⟩ 0 false) {}
  check (result.isOk && state.trace == ["compat", "storageLive", "place:false", "copy", "protect"]) "pass order"
  let failProtect := { hooks with protectArgument := fun _ _ => blocked "protect" }
  let (state, result) := Call.run (Call.passArgument failProtect () (.InPlace mplace) layout layout 0 ⟨1, #[]⟩ 0 false) {}
  check (!result.isOk && state.trace == ["compat", "storageLive", "place:false", "copy", "protect"]) "protect failure state"
  let failCompat := { hooks with checkArgumentCompat := fun _ _ _ => log "compat" false }
  let (state, result) := Call.run (Call.passArgument failCompat () (.InPlace mplace) layout layout 0 ⟨1, #[]⟩ 0 false) {}
  check (!result.isOk && state.trace == ["compat"]) "ABI mismatch before live"
  let request : CallRequest Unit Unit Bool TestAbi := {
    callee := .Instance 0
    callerAbi := false
    callerFnAbi := some ⟨#[layout], layout, true, false, 1⟩
    args := #[.InPlace mplace]
    withCallerLocation := false
    destination := runtimePlace
    target := some 1
    unwind := .Continue
  }
  let (state, result) := Call.run (Call.initFnCall hooks () 4 request) {}
  check result.isOk "init call"
  check (state.trace == ["findMir", "requiresLocation", "fnAbi", "targetFeatures", "placeToOp", "pushRaw", "nonCapturing",
    "retag:Miri.TreeBorrows.RetagPolicy.RetagMode.FnEntry", "localLayout", "compat", "storageLive", "place:false", "copy", "protect", "restoreRetag", "compat", "afterFrameInit", "pushDone"]) "frame init source order"
  let badReturn := { hooks with checkArgumentCompat := fun _ _ _ => do
    let state ← get
    log "compat" (!state.trace.contains "restoreRetag") }
  let (state, result) := Call.run (Call.initFnCall badReturn () 4 request) {}
  check (!result.isOk && state.index == 1 && state.trace.getLast? == some "compat") "return ABI failure retains frame"
  let term : Miri.MIR.Terminator := ⟨⟨⟨0⟩, 0⟩,
    .Call (.Copy ⟨0, #[]⟩) #[⟨⟨0⟩, .Copy ⟨1, #[]⟩⟩] ⟨2, #[]⟩ (some 1) .Continue .Normal ⟨0⟩⟩
  let (state, result) := Call.run (Call.evalCallTerminator hooks () 4 term) {}
  check result.isOk "top-level Call"
  let exitHooks := { hooks with
    frameIndex := do
      let state ← get
      if state.empty then throw (.stack .emptyStack)
      pure state.index
    findMirOrEvalFn := fun _ _ _ _ _ _ _ => do
      modify fun state => {state with empty := true}
      pure none }
  let (_, exitResult) := Call.run (Call.evalCallTerminator exitHooks () 4 term) {}
  check exitResult.isOk "call that clears the stack must be accepted"
  let stuckHooks := { hooks with findMirOrEvalFn := fun _ _ _ _ _ _ _ => pure none }
  let (_, stuckResult) := Call.run (Call.evalCallTerminator stuckHooks () 4 term) {}
  check (!stuckResult.isOk) "call with unchanged nonempty stack must fail"
  let noReturn : Miri.MIR.Terminator := ⟨⟨⟨0⟩, 0⟩,
    .Call (.Copy ⟨0, #[]⟩) #[⟨⟨0⟩, .Copy ⟨1, #[]⟩⟩] ⟨2, #[]⟩ none .Continue .Normal ⟨0⟩⟩
  let (_, noReturnResult) := Call.run (Call.evalCallTerminator stuckHooks () 4 noReturn) {}
  check (!noReturnResult.isOk) "non-returning call with unchanged stack must fail"
  check (state.trace.take 8 == ["place:false", "operand", "operand", "signature", "functionKind", "resolve", "fnAbi", "requiresLocation"]) "destination before callee and args"
  let (state, result) := Call.run (Call.initFnCall hooks () 0 request) {}
  check (!result.isOk && state.trace.isEmpty) "runner budget exhaustion"
  -- Every source instance/shim arm goes to its corresponding dispatcher.
  let shims : Array CallShimKind := #[.VTable 0, .Reify 0 none, .FnPtr 0 0,
    .ClosureOnce 0 0 false, .ConstructCoroutineInClosure 0 false, .ThreadLocal 0,
    .FutureDropPoll 0 0 0, .DropGlue 0 none, .Clone 0 0, .FnPtrAsPtr 0 0,
    .FnPtrFromPtr 0 0, .AsyncDropGlueCtor 0 0, .AsyncDropGlue 0 0]
  for shim in shims do
    let shimHooks := { hooks with instanceKind := fun id => if id == 1 then pure (.Shim shim) else hooks.instanceKind id }
    let (state, result) := Call.run (Call.initFnCall shimHooks () 4
      { request with callee := .Instance 1 }) {}
    check (result.isOk && state.trace.head? == some "findMir" &&
      state.frame.functionInstance == 1) "shim dispatch retains canonical identity"
  let fallback := { hooks with callIntrinsic := fun _ _ _ _ _ _ => log "intrinsic" (some 0) }
  let (state, result) := Call.run (Call.initFnCall fallback () 4
    { request with callee := .Instance 2 }) {}
  check (result.isOk && state.trace.take 3 == ["intrinsic", "requiresLocation", "findMir"]) "intrinsic fallback"
  let llvm := { hooks with callLlvmIntrinsic := fun _ _ _ _ _ => log "llvm" () }
  let (state, result) := Call.run (Call.initFnCall llvm () 1
    { request with callee := .Instance 3, callerFnAbi := none }) {}
  check (result.isOk && state.trace == ["llvm"]) "LLVM without ABI"
  let foreign := { hooks with callExtra := fun _ _ _ _ _ _ _ => log "foreign" () }
  let (state, result) := Call.run (Call.initFnCall foreign () 1 { request with callee := .Other () }) {}
  check (result.isOk && state.trace == ["foreign"]) "foreign function pointer"
  let virtual := { hooks with resolveVirtual := fun _ _ _ _ abi args => log "virtual" (0, abi, args) }
  let (state, result) := Call.run (Call.initFnCall virtual () 4
    { request with callee := .Instance 4 }) {}
  check (result.isOk && state.trace.take 2 == ["virtual", "findMir"]) "virtual dispatch"
  let spread := { hooks with
    findMirOrEvalFn := fun _ inst _ _ _ _ _ => log "findMir" (some (loaded ⟨1, by decide⟩, inst)) }
  let (state, result) := Call.run (Call.initFnCall spread () 4 request) {}
  check (result.isOk && state.trace.contains "tupleFields") "spread argument"
  let closure := { hooks with
    nonCapturingClosure := fun _ _ _ => log "nonCapturing" true }
  let (state, result) := Call.run (Call.initFnCall closure () 4 request) {}
  check (result.isOk && !state.trace.contains "copy" && state.trace.contains "storageLive") "noncapturing closure self"
  let variadicAbi : TestAbi := ⟨#[layout], layout, true, true, 0⟩
  let variadic := { hooks with
    fnAbiOfInstance := fun _ _ extra => do
      unless extra.isEmpty do blocked "callee ABI received caller variadic types"
      log "fnAbi" {variadicAbi with args := #[]}
    allocateStack := fun _ _ => log "allocateStack" mplace
    copyToMemory := fun _ _ _ => log "copyToMemory" ()
    vaListPtr := fun _ _ => log "vaListPtr" ⟨Size.ZERO, some ()⟩
    writeZeroBytes := fun _ _ _ => log "writeZeroBytes" ()
    vaListKeyField := fun _ _ => log "vaListKeyField" mplace
    writePointerToMemory := fun _ _ _ => log "writePointerToMemory" () }
  let (state, result) := Call.run (Call.initFnCall variadic () 4 { request with callerFnAbi := some variadicAbi }) {}
  check (result.isOk && state.frame.vaList.size == 1 && state.trace.contains "writePointerToMemory") "varargs initialize and ownership"
  let tailFrame := { frame with returnContinuation := .goto (some 7) .Continue }
  let evaluated : EvaluatedCall Unit Unit Bool TestAbi := {
    callee := request.callee
    args := request.args
    callerAbi := false
    fnAbi := request.callerFnAbi
    withCallerLocation := false
  }
  let (state, result) := Call.run (Call.initFnTailCall hooks () 4 evaluated) { frame := tailFrame, index := 1 }
  check (result.isOk && state.index == 1 && state.trace.head? == some "popRaw" &&
    state.trace.getLast? == some "cleanup" && !state.trace.contains "protect") "tail call copies args before pop, cleanup after init"
  let dropped := { hooks with
    isDynamic := fun _ => log "isDynamic" true
    unpackDynForDrop := fun _ p => log "unpackDyn" p
    resolveDropGlue := fun _ _ => log "resolveDrop" 5
    mplaceToMutRef := fun _ _ => log "mutRef" op
    fakeUnitReturn := fun _ => log "fakeUnit" runtimePlace }
  let (state, result) := Call.run (Call.initDropInPlaceCall dropped () 4 runtimePlace 6 1 .Continue) {}
  check (result.isOk && state.trace.take 7 == ["forceAllocation", "isDynamic", "unpackDyn", "resolveDrop", "fnAbi", "mutRef", "fakeUnit"]) "dynamic drop resolution"
  let trackMismatch := { hooks with requiresCallerLocation := fun _ => log "requiresLocation" true }
  let (state, result) := Call.run (Call.initFnCall trackMismatch () 4 request) {}
  check (!result.isOk && state.index == 0 && state.trace == ["findMir", "requiresLocation"]) "track caller mismatch before frame push"
  let conventionMismatch := { hooks with sameConvention := fun _ _ => false }
  let (state, result) := Call.run (Call.initFnCall conventionMismatch () 4 request) {}
  check (!result.isOk && state.index == 0 && !state.trace.contains "targetFeatures") "convention mismatch before features and push"
  let failFeatures := { hooks with checkTargetFeatures := fun _ _ => blocked "targetFeatures" }
  let (state, result) := Call.run (Call.initFnCall failFeatures () 4 request) {}
  check (!result.isOk && state.index == 0 && state.trace.getLast? == some "targetFeatures") "feature failure before destination read and push"
  let (state, result) := Call.run (Call.initFnCall foreign () 1
    { request with callee := .Other (), callerFnAbi := none }) {}
  check (!result.isOk && state.trace.isEmpty) "foreign call requires ABI"
  let failedVarargs := { variadic with
    checkArgumentCompat := fun _ _ _ => blocked "unexpected vararg compatibility query"
    allocateStack := fun _ _ => do
      let s ← get
      if s.trace.contains "copyToMemory" then blocked "allocateStack"
      else log "allocateStack" mplace }
  let (state, result) := Call.run (Call.allocateVarargs failedVarargs ()
    #[(.Copy op, layout), (.Copy op, layout)]) {}
  check (!result.isOk && state.trace == ["allocateStack", "copyToMemory", "allocateStack"])
    "varargs partial allocation remains on later error without callee ABI queries"
