import Miri.Interpreter.PlaceMachine

/-! Regression tests verifying that `PlaceMachine.trySnapshotMPlace` frees the
temporary stack allocation it creates if `copyRawMPlace` or
`writeMemoryRawUninit` fails, while preserving the original error even when
deallocation itself returns a secondary error. -/
namespace MiriTests.Regression.TrySnapshotMPlaceCleanup

open Miri Miri.ABI Miri.Interpreter Miri.Memory Miri.TreeBorrows

private def assertTrue (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private structure TestUser where
  deallocAttempted : Array (Pointer (Option Provenance)) := #[]
  deallocated : Array (Pointer (Option Provenance)) := #[]
  deriving Repr

private def srcAllocId : AllocId := ⟨1, by decide⟩
private def rootTag : BorTag := ⟨1, by decide⟩

private def layoutOf (n : UInt64) : LocalLayout := ⟨0, {
  fields := .Primitive
  variants := .Single 0
  backendRepr := .Memory (sized := true)
  largestNiche := none
  uninhabited := false
  align := .new Align.ONE
  size := Size.ofBytes n
  maxReprAlign := none
  unadjustedAbiAlign := Align.ONE
  reprC := false
  randomizationSeed := 0 }⟩

private def mkInitialState (srcAlloc : Allocation Provenance Unit) :
    MachineHooks.State Unit TestUser :=
  let (memory0, _) := (MemoryState.empty : MemoryState Provenance BorrowTree Unit).reserveAllocId
  let memory : MemoryState Provenance BorrowTree Unit := {
    memory0 with
    live := Std.ExtTreeMap.ofArray (β := LocalAllocation Provenance BorrowTree Unit)
      #[(srcAllocId, ⟨.stack, srcAlloc.withExtra (BorrowTree.new rootTag srcAlloc.byteSize)⟩)] }
  ⟨⟨#[]⟩, ⟨memory, none, none, Miri.Concurrency.ThreadManager.initial false, {}, #[], {}, false⟩⟩

private def mkAccessConfig
    (failResolveOn : Pointer (Option Provenance) → Option StepError := fun _ => none) :
    PlaceMachine.AccessConfig Unit TestUser := {
  runtime := RuntimeTargetDataLayout.default
  ghostMode := false
  globalKind := none
  globalHooks := {
    synchronizeMemory := fun _ state => state
    evaluateStaticInitializer := fun memory s _ => ⟨memory, s, .error "no statics"⟩
    beforeAccessGlobal := fun memory s _ _ _ _ => ⟨memory, s, .error "no globals"⟩
    adjustGlobalAllocation := fun memory s _ _ => ⟨memory, s, .error "no globals"⟩ }
  dynamicLayout := fun memory s _ => ⟨memory, s, .error "no DST"⟩
  resolvePointer := fun _ ptr _ => do
    if let some err := failResolveOn ptr then
      throw err
    match ptr.provenance with
    | some (.concrete id tag) => pure (.ok ⟨id, ptr.offset, .concrete tag⟩)
    | some .wildcard => throw (.invalidProgram "unexpected wildcard provenance")
    | none => pure (.error ptr.offset.bytes)
  beforeAllocationAccess := fun _ => pure ()
  diagnostic := fun _ _ _ => pure ()
  weakMemoryWrite := fun _ _ => pure ()
  syncAccess := fun _ _ _ => pure ()
  retainTouched := fun machine _ => machine
  memoryError := fun err => .undefinedBehavior (reprStr err)
  deinitMovedPlace := true }

private def mkAllocConfig : PlaceMachine.AllocationConfig Unit TestUser := {
  maximumObjectSize := Size.ofBytes 1024
  zeroedStorage := fun size _ => some (Array.replicate size.bytes.toNat 0)
  diagnostic := fun _ _ _ => pure ()
  allocationTail := fun _ _ _ => pure ()
  adjustRootAddress := fun id tag => pure ⟨Size.ZERO, .concrete id tag⟩ }

private def mkDeallocateStack
    (deallocFail : Option StepError := none) :
    Pointer (Option Provenance) → PlaceMachine.M Unit TestUser Unit := fun ptr => do
  modify fun st => {
    st with
    machine := {
      st.machine with
      user := { st.machine.user with deallocAttempted := st.machine.user.deallocAttempted.push ptr } } }
  if let some err := deallocFail then
    throw err
  let some (.concrete id _) := ptr.provenance | throw (.invalidProgram "missing concrete provenance on dealloc")
  modify fun st => {
    st with
    machine := {
      st.machine with
      memory := { st.machine.memory with live := st.machine.memory.live.erase id }
      user := { st.machine.user with deallocated := st.machine.user.deallocated.push ptr } } }

private def srcOp (size : UInt64) : OpTy Provenance :=
  ⟨.indirect ⟨⟨Size.ZERO, some (.concrete srcAllocId rootTag)⟩, .none, none⟩, layoutOf size⟩

private def checkCopyRawMPlaceFailureFreesSnapshot : IO Unit := do
  let .ok srcAlloc := Allocation.fromBytes (Prov := Provenance) #[11, 22, 33, 44] Align.ONE .Mut
    | throw (IO.userError "failed to build src allocation")
  let init := mkInitialState srcAlloc
  let copyErr : StepError := .invalidProgram "injected copyRawMPlace destination failure"
  -- Fail resolvePointer on any newly allocated snapshot (id != srcAllocId).
  let accessCfg := mkAccessConfig (failResolveOn := fun ptr =>
    match ptr.provenance with
    | some (.concrete id _) => if id != srcAllocId then some copyErr else none
    | _ => none)
  let dealloc := mkDeallocateStack
  match PlaceMachine.trySnapshotMPlace accessCfg mkAllocConfig dealloc (srcOp 4) true init with
  | .ok _ _ => throw (IO.userError "expected copyRawMPlace failure, got ok")
  | .error err st =>
    assertTrue (err == copyErr)
      s!"expected copyRawMPlace error to be preserved, got {reprStr err}"
    assertTrue (st.machine.user.deallocAttempted.size == 1)
      s!"expected 1 deallocateStack attempt on copyRawMPlace error, got {reprStr st.machine.user.deallocAttempted}"
    assertTrue (st.machine.user.deallocated == st.machine.user.deallocAttempted)
      s!"expected snapshot slot to be deallocated: {reprStr st.machine.user}"
    let liveKeys := st.machine.memory.live.keys
    assertTrue (liveKeys == [srcAllocId])
      s!"expected only srcAllocId live after snapshot cleanup, got {reprStr liveKeys}"

private def checkCopyRawMPlaceFailurePreservesErrorOnDeallocFailure : IO Unit := do
  let .ok srcAlloc := Allocation.fromBytes (Prov := Provenance) #[11, 22, 33, 44] Align.ONE .Mut
    | throw (IO.userError "failed to build src allocation")
  let init := mkInitialState srcAlloc
  let copyErr : StepError := .invalidProgram "primary copyRawMPlace error"
  let secondaryErr : StepError := .invalidProgram "secondary dealloc error"
  let accessCfg := mkAccessConfig (failResolveOn := fun ptr =>
    match ptr.provenance with
    | some (.concrete id _) => if id != srcAllocId then some copyErr else none
    | _ => none)
  let dealloc := mkDeallocateStack (deallocFail := some secondaryErr)
  match PlaceMachine.trySnapshotMPlace accessCfg mkAllocConfig dealloc (srcOp 4) true init with
  | .ok _ _ => throw (IO.userError "expected copyRawMPlace failure, got ok")
  | .error err st =>
    assertTrue (err == copyErr)
      s!"expected primary copyRawMPlace error to be preserved over secondary dealloc error, got {reprStr err}"
    assertTrue (st.machine.user.deallocAttempted.size == 1)
      s!"expected deallocateStack to be attempted once, got {reprStr st.machine.user.deallocAttempted}"

private def checkWriteMemoryRawUninitFailureFreesSnapshot : IO Unit := do
  -- Build an 8-byte mutable allocation with two 4-byte pointer provenance entries
  -- at offsets 0 and 4 via the public `Allocation.writePointer` API, then snapshot
  -- a 6-byte moved slice [0, 6) under an 8-byte pointer runtime:
  -- `copyRawMPlace` inspects only the first overlapping entry at offset 0
  -- (0 + 8 <= 8, succeeds), while `writeMemoryRawUninit` clears [0, 6) and
  -- inspects the last overlapping entry at offset 4 (4 + 8 > 8, fails with
  -- `fragmentSliceOutOfBounds`).
  let .ok baseAlloc := Allocation.fromBytes (Prov := Provenance)
      #[1, 2, 3, 4, 5, 6, 7, 8] Align.ONE .Mut
    | throw (IO.userError "failed to build base allocation")
  let layout32 : TargetDataLayout := ⟨.little, .w32⟩
  let ptrVal : Pointer Provenance := ⟨Size.ZERO, .concrete srcAllocId rootTag⟩
  let .ok () alloc1 := Allocation.writePointer layout32 (allocRange Size.ZERO (Size.ofBytes 4)) ptrVal baseAlloc
    | throw (IO.userError "failed to write first pointer provenance")
  let .ok () srcAlloc := Allocation.writePointer layout32 (allocRange (Size.ofBytes 4) (Size.ofBytes 4)) ptrVal alloc1
    | throw (IO.userError "failed to write second pointer provenance")
  let init := mkInitialState srcAlloc
  let accessCfg := mkAccessConfig
  let dealloc := mkDeallocateStack
  match PlaceMachine.trySnapshotMPlace accessCfg mkAllocConfig dealloc (srcOp 6) true init with
  | .ok _ _ => throw (IO.userError "expected writeMemoryRawUninit failure, got ok")
  | .error err st =>
    let expectedErr : StepError :=
      .undefinedBehavior (reprStr (MemoryOperandError.allocation
        (.provenance (.fragmentSliceOutOfBounds (Size.ofBytes 4) (Size.ofBytes 8) 8))))
    assertTrue (err == expectedErr)
      s!"expected writeMemoryRawUninit fragmentSliceOutOfBounds error, got {reprStr err}"
    assertTrue (st.machine.user.deallocAttempted.size == 1)
      s!"expected 1 deallocateStack attempt on writeMemoryRawUninit error, got {reprStr st.machine.user.deallocAttempted}"
    assertTrue (st.machine.user.deallocated == st.machine.user.deallocAttempted)
      s!"expected snapshot slot to be deallocated on writeMemoryRawUninit error: {reprStr st.machine.user}"
    let liveKeys := st.machine.memory.live.keys
    assertTrue (liveKeys == [srcAllocId])
      s!"expected only srcAllocId live after writeMemoryRawUninit cleanup, got {reprStr liveKeys}"

private def checkTrySnapshotMPlaceSuccess : IO Unit := do
  let .ok srcAlloc := Allocation.fromBytes (Prov := Provenance) #[10, 20, 30, 40] Align.ONE .Mut
    | throw (IO.userError "failed to build src allocation")
  let init := mkInitialState srcAlloc
  let accessCfg := mkAccessConfig
  let dealloc := mkDeallocateStack
  match PlaceMachine.trySnapshotMPlace accessCfg mkAllocConfig dealloc (srcOp 4) true init with
  | .error err _ => throw (IO.userError s!"expected trySnapshotMPlace success, got {reprStr err}")
  | .ok none _ => throw (IO.userError "expected some snap, got none")
  | .ok (some snap) st =>
    assertTrue st.machine.user.deallocAttempted.isEmpty
      s!"expected no deallocateStack calls on success, got {reprStr st.machine.user.deallocAttempted}"
    let some (.concrete snapId _) := snap.mplace.ptr.provenance
      | throw (IO.userError "expected concrete provenance on snapshot")
    let some snapEntry := st.machine.memory.live[snapId]?
      | throw (IO.userError "expected snapshot allocation to remain live on success")
    let .ok snapBytes := snapEntry.allocation.getBytesUnchecked (allocRange Size.ZERO (Size.ofBytes 4))
      | throw (IO.userError "failed to inspect snapshot bytes")
    assertTrue (snapBytes == #[10, 20, 30, 40])
      s!"expected snapshot bytes to match source, got {reprStr snapBytes}"
    let some srcEntry := st.machine.memory.live[srcAllocId]?
      | throw (IO.userError "expected source allocation to remain live")
    let .ok (.error _) := srcEntry.allocation.initializationMask.isRangeInitialized (allocRange Size.ZERO (Size.ofBytes 4))
      | throw (IO.userError "expected moved source bytes to be marked uninitialized")

def runChecks : IO Unit := do
  checkCopyRawMPlaceFailureFreesSnapshot
  checkCopyRawMPlaceFailurePreservesErrorOnDeallocFailure
  checkWriteMemoryRawUninitFailureFreesSnapshot
  checkTrySnapshotMPlaceSuccess
  IO.println "PlaceMachine.trySnapshotMPlace cleanup on error: PASS"

end MiriTests.Regression.TrySnapshotMPlaceCleanup

def main : IO Unit :=
  MiriTests.Regression.TrySnapshotMPlaceCleanup.runChecks
