import empty_function.AllocatorActive
import empty_function.ProjectedAllocation
import empty_function.RawResources
namespace EmptyFunction.ProjectedReserveTotal
open Miri Miri.ABI Miri.Memory Miri.MIR Miri.Interpreter Miri.Input Miri.TreeBorrows
open EmptyFunction.WholeCall EmptyFunction.Specification
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- Actual successful reservation provides freshness without numeric headroom;
checked exhaustion remains the exact pure error branch. -/
theorem total (s : Static) (p : Packet) (input : InputDraft.CurrentInputDraft s p)
    (needed : InputDraft.NeedsEnclosingAllocation p) :
    (∃ reserved error, p.before.machine.memory.reserveAllocId = (reserved,.error error)) ∨
    (∃ (reserved : MemoryState Provenance BorrowTree MiriMemoryKind) (id : AllocId),
      p.before.machine.memory.reserveAllocId = (reserved,.ok id) ∧
      reserved.live = p.before.machine.memory.live ∧
      p.before.machine.user.payload.payload.user.runtime.extras.allocations.any (fun row => row.1 == id) = false ∧
      p.before.machine.user.addresses.baseAddr.find? (fun row => row.allocId == id) = none ∧
      p.before.machine.memory.live[id]? = none) := by
  cases reservedEq : p.before.machine.memory.reserveAllocId with
  | mk reserved outcome =>
    cases outcome with
    | error error => exact Or.inl ⟨reserved,error,rfl⟩
    | ok id =>
      obtain ⟨unissued, missingLive⟩ := MemoryState.reserveAllocId_fresh _ _ _ reservedEq
      have representation := input.projectedAllocator needed (AllocatorActive.of_success _ _ _ reservedEq)
      have fields := ProjectedAllocation.reserve_registry p.before.machine.memory
      rw [reservedEq] at fields
      refine Or.inr ⟨reserved,id,rfl,fields.1,?_,?_,missingLive⟩
      · apply Array.any_eq_false.mpr
        intro index valid found
        exact unissued (by simpa only [beq_iff_eq.mp found] using
          representation.extrasIssued _ (Array.getElem_mem valid))
      · apply Array.find?_eq_none.mpr
        intro row member found
        exact unissued (by simpa only [beq_iff_eq.mp found] using representation.basesIssued row member)
end EmptyFunction.ProjectedReserveTotal
