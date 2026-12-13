import Miri.Verification.CanonicalStepWP
import Miri.Verification.CallDispatchWP
import Miri.Verification.CallLifecycleWP

namespace MiriTests.Verification.CallWP

open Miri.Interpreter Miri.MIR Miri.Memory Miri.Verification Std.WP

set_option experimental.vcgen true

variable {K U O X Host : Type} [DecidableEq K]
local notation "Config" => ExecutionMachine.Config K U Unit O X Host
local notation "State" => MachineHooks.State K U
local notation "MachineFrame" => Frame Provenance LocalLayout MachineHooks.FrameExtra

private abbrev calls (config : Config) (limits : ExecutionMachine.Limits) :=
  ExecutionMachine.callHooks (ExecutionMachine.withValidation config limits) limits

private theorem stepOfSelected (config : Config) (limits : ExecutionMachine.Limits)
    (before : State) (frame : MachineFrame) (loc : Location) (block : BasicBlock)
    (post : Bool → State → Prop) (onError : StepError → State → Prop)
    (current : before.stack.currentFrame? = some frame)
    (pc : frame.location = .mir loc) (selected : frame.body.basicBlocks[loc.block]? = some block)
    (slot : block.statements[loc.statementIndex]? = none)
    (prepared : let checked := ExecutionMachine.withValidation config limits
      TerminatorMachine.beforeTerminatorWithChoice checked.terminators (checked.preemptionChoice ()) before =
        .ok () before)
    (checked : CanonicalStepWP.selectedTerminatorPre config limits () block.terminator
      (post true) onError before) :
    Triple (StepWP.OutcomeStep.step (hooks := ExecutionMachine.stepHooks config limits)
      (allowed := fun _ _ => True)) (· = before) post onError := by
  vcgen
  rename_i state atEntry
  subst state
  intro choice _
  cases choice
  simpa only [CanonicalStepWP.choicePre, StepWP.driverChoicePreWith, current, pc, selected, slot,
    CanonicalStepWP.terminatorPre, ← RvalueWP.actionPre_eq_wp, RvalueWP.actionPre_ok prepared] using checked

/-- A failed return-place computation ends the call before callee evaluation.
The error continuation observes the state left by that computation. -/
theorem callDestinationFailure (config : Config) (limits : ExecutionMachine.Limits)
    (before failed : State) (frame : MachineFrame) (loc : Location) (block : BasicBlock)
    (func : Operand) (args : Array SpannedOperand) (dest : Place) (span : SpanRef)
    (error : StepError) (post : Bool → State → Prop) (onError : StepError → State → Prop)
    (current : before.stack.currentFrame? = some frame)
    (pc : frame.location = .mir loc) (selected : frame.body.basicBlocks[loc.block]? = some block)
    (slot : block.statements[loc.statementIndex]? = none)
    (opcode : block.terminator.kind = .Call func args dest (some 1) .Continue .Normal span)
    (prepared : let checked := ExecutionMachine.withValidation config limits
      TerminatorMachine.beforeTerminatorWithChoice checked.terminators (checked.preemptionChoice ()) before =
        .ok () before)
    (indexed : (calls config limits).frameIndex before = .ok (before.stack.frames.size - 1) before)
    (active : (calls config limits).getFrame before = .ok frame before)
    (rejected : (calls config limits).evalPlace () dest false before = .error error failed)
    (classified : onError error failed) :
    Triple (StepWP.OutcomeStep.step (hooks := ExecutionMachine.stepHooks config limits)
      (allowed := fun _ _ => True)) (· = before) post onError := by
  apply stepOfSelected config limits before frame loc block post onError current pc selected slot prepared
  simp only [CanonicalStepWP.selectedTerminatorPre, opcode, CallWP.callPre,
    RvalueWP.actionPre_ok indexed, RvalueWP.actionPre_ok active]
  simpa only [RvalueWP.actionPre, rejected] using classified

/-- The call budget is charged only once destination and callee evaluation
have completed. The exhaustion continuation sees their final state. -/
theorem callDispatchExhaustion (config : Config) (limits : ExecutionMachine.Limits)
    (before afterDest ready : State) (frame : MachineFrame) (loc : Location) (block : BasicBlock)
    (func : Operand) (args : Array SpannedOperand) (dest : Place) (span : SpanRef)
    (destination : RuntimeStackPlace Provenance) (evaluated : EvaluatedCall Provenance O X (Miri.ABI.FnAbi TyId))
    (post : Bool → State → Prop) (onError : StepError → State → Prop)
    (current : before.stack.currentFrame? = some frame)
    (pc : frame.location = .mir loc) (selected : frame.body.basicBlocks[loc.block]? = some block)
    (slot : block.statements[loc.statementIndex]? = none)
    (opcode : block.terminator.kind = .Call func args dest (some 1) .Continue .Normal span)
    (prepared : let checked := ExecutionMachine.withValidation config limits
      TerminatorMachine.beforeTerminatorWithChoice checked.terminators (checked.preemptionChoice ()) before =
        .ok () before)
    (indexed : (calls config limits).frameIndex before = .ok (before.stack.frames.size - 1) before)
    (active : (calls config limits).getFrame before = .ok frame before)
    (place : (calls config limits).evalPlace () dest false before = .ok destination afterDest)
    (read : Call.evalCalleeAndArgs (calls config limits) () func args dest afterDest = .ok evaluated ready)
    (hTemps : evaluated.tempAllocs.isEmpty = true)
    (budget : limits.callDispatch = 0)
    (classified : onError (.resourceExhaustion "call dispatch budget exhausted") ready) :
    Triple (StepWP.OutcomeStep.step (hooks := ExecutionMachine.stepHooks config limits)
      (allowed := fun _ _ => True)) (· = before) post onError := by
  apply stepOfSelected config limits before frame loc block post onError current pc selected slot prepared
  simpa only [CanonicalStepWP.selectedTerminatorPre, opcode, CallWP.callPre,
    RvalueWP.actionPre_ok indexed, RvalueWP.actionPre_ok active, RvalueWP.actionPre_ok place,
    RvalueWP.actionPre_ok read, budget, CallWP.dispatchPre,
    Call.deallocateTempArgs_empty (calls config limits) () evaluated.tempAllocs hTemps,
    RvalueWP.actionPre_pure] using classified

/-- A root tail call rejects after the raw pop. Dispatch and detached-frame
cleanup are skipped, and the error handler receives the state after the pop. -/
theorem tailCallRootFailure (config : Config) (limits : ExecutionMachine.Limits)
    (before ready afterPop : State) (frame : MachineFrame) (loc : Location) (block : BasicBlock)
    (func : Operand) (args : Array SpannedOperand) (span : SpanRef) (cleanup : Bool)
    (evaluated : EvaluatedCall Provenance O X (Miri.ABI.FnAbi TyId))
    (post : Bool → State → Prop) (onError : StepError → State → Prop)
    (hDeinit : config.deinitMovedPlace = false)
    (hAccess : config.access.deinitMovedPlace = false)
    (hTemps : evaluated.tempAllocs.isEmpty = true)
    (current : before.stack.currentFrame? = some frame)
    (pc : frame.location = .mir loc) (selected : frame.body.basicBlocks[loc.block]? = some block)
    (slot : block.statements[loc.statementIndex]? = none)
    (opcode : block.terminator.kind = .TailCall func args span)
    (prepared : let checked := ExecutionMachine.withValidation config limits
      TerminatorMachine.beforeTerminatorWithChoice checked.terminators (checked.preemptionChoice ()) before =
        .ok () before)
    (indexed : (calls config limits).frameIndex before = .ok (before.stack.frames.size - 1) before)
    (read : Call.evalCalleeAndArgs (calls config limits) () func args ⟨0, #[]⟩ before = .ok evaluated ready)
    (popped : (calls config limits).popRaw () ready = .ok frame afterPop)
    (root : frame.returnContinuation = .stop cleanup)
    (classified : onError (.invalidProgram "cannot tailcall as root of stack") afterPop) :
    Triple (StepWP.OutcomeStep.step (hooks := ExecutionMachine.stepHooks config limits)
      (allowed := fun _ _ => True)) (· = before) post onError := by
  apply stepOfSelected config limits before frame loc block post onError current pc selected slot prepared
  have hCallDeinit : (calls config limits).deinitMovedPlace = false := by
    simp [calls, ExecutionMachine.callHooks, ExecutionCalls.make, ExecutionMachine.operandHooks,
      ExecutionMachine.withValidation, ExecutionMachine.deinitEnabled, hDeinit, hAccess]
  simpa only [CanonicalStepWP.selectedTerminatorPre, opcode, CallWP.tailCallPre, CallWP.tailDispatchPre,
    RvalueWP.actionPre_ok indexed, RvalueWP.actionPre_ok read, hCallDeinit, Bool.false_eq_true, ↓reduceIte,
    Call.cleanupTempArgsOnError_empty (calls config limits) () evaluated.tempAllocs hTemps,
    Call.cleanupTempArgsOnError_empty (calls config limits) () (evaluated.tempAllocs ++ #[]) (by simpa using hTemps),
    RvalueWP.actionPre_bind_fun, RvalueWP.actionPre_pure,
    RvalueWP.actionPre_ok popped, root, RvalueWP.actionPre_throw] using classified

/-- A direct item call with no arguments resolves its operand and compiler
queries, prepares the callee frame, and passes the progress guard. -/
theorem callDirectItem (config : Config) (limits : ExecutionMachine.Limits)
    (before ready entered : State) (frame : MachineFrame) (loc : Location) (block : BasicBlock)
    (func : Operand) (dest : Place) (span : SpanRef) (remaining : Nat)
    (destination : RuntimeStackPlace Provenance) (operand : OpTy Provenance)
    (definition itemDef : DefId) (genericArgs : Array GenericArg) (fnInstance loadedInstance : CallInstance)
    (externAbi : X) (abi : Miri.ABI.FnAbi TyId) (body : LoadedBody)
    (post : Bool → State → Prop) (onError : StepError → State → Prop)
    (current : before.stack.currentFrame? = some frame)
    (pc : frame.location = .mir loc) (selected : frame.body.basicBlocks[loc.block]? = some block)
    (slot : block.statements[loc.statementIndex]? = none)
    (opcode : block.terminator.kind = .Call func #[] dest (some 1) .Unreachable .Normal span)
    (prepared : let checked := ExecutionMachine.withValidation config limits
      TerminatorMachine.beforeTerminatorWithChoice checked.terminators (checked.preemptionChoice ()) before =
        .ok () before)
    (indexed : (calls config limits).frameIndex before = .ok (before.stack.frames.size - 1) before)
    (active : (calls config limits).getFrame before = .ok frame before)
    (place : (calls config limits).evalPlace () dest false before = .ok destination ready)
    (read : (calls config limits).evalOperand () func ready = .ok operand ready)
    (signature : (calls config limits).functionSignature () operand.layout ready = .ok (0, externAbi) ready)
    (kind : (calls config limits).functionKind operand.layout.ty ready =
      .ok (.FnDef definition genericArgs) ready)
    (resolved : (calls config limits).resolve () definition genericArgs ready = .ok fnInstance ready)
    (item : (calls config limits).instanceKind fnInstance ready = .ok (.Item itemDef) ready)
    (computed : (calls config limits).fnAbiOfInstance () fnInstance #[] ready = .ok abi ready)
    (location : (calls config limits).requiresCallerLocation fnInstance ready = .ok false ready)
    (hDeinit : config.deinitMovedPlace = false)
    (hAccess : config.access.deinitMovedPlace = false)
    (ordinary : (calls config limits).isRustCall externAbi = false)
    (found : (calls config limits).findMirOrEvalFn () fnInstance abi #[] destination (some 1) .Unreachable ready =
      .ok (some (body, loadedInstance)) ready)
    (initialized : Call.initStackFrame (calls config limits) () loadedInstance body abi #[] false destination
      (.goto (some 1) .Unreachable) ready = .ok () entered)
    (notEmpty : (calls config limits).stackIsEmpty entered = .ok false entered)
    (nextIndex : (calls config limits).frameIndex entered = .ok before.stack.frames.size entered)
    (advanced : entered.stack.frames.size = before.stack.frames.size + 1)
    (positive : 0 < before.stack.frames.size)
    (budget : limits.callDispatch = remaining + 1)
    (success : post true entered) :
    Triple (StepWP.OutcomeStep.step (hooks := ExecutionMachine.stepHooks config limits)
      (allowed := fun _ _ => True)) (· = before) post onError := by
  apply stepOfSelected config limits before frame loc block post onError current pc selected slot prepared
  have hCallDeinit : (calls config limits).deinitMovedPlace = false := by
    simp [calls, ExecutionMachine.callHooks, ExecutionCalls.make, ExecutionMachine.operandHooks,
      ExecutionMachine.withValidation, ExecutionMachine.deinitEnabled, hDeinit, hAccess]
  have evaluated := CallWP.evalNoArgsItem (calls config limits) () func dest ready ready ready ready ready ready ready
    ready operand externAbi definition genericArgs fnInstance itemDef abi false hCallDeinit read signature kind resolved
    item computed location
  simp only [CanonicalStepWP.selectedTerminatorPre, opcode, CallWP.callPre,
    RvalueWP.actionPre_ok indexed, RvalueWP.actionPre_ok active, RvalueWP.actionPre_ok place,
    RvalueWP.actionPre_ok evaluated, budget, ite_self]
  let request : CallRequest Provenance O X (Miri.ABI.FnAbi TyId) :=
    ⟨.Instance fnInstance, externAbi, some abi, #[], false, destination, some 1, .Unreachable, #[]⟩
  have direct (finish : State → Prop) :=
    CallWP.dispatchPre_item (calls config limits) () remaining request finish onError ready ready ready
      fnInstance loadedInstance itemDef body abi hCallDeinit rfl rfl rfl item ordinary
      (by simpa only [request, ite_self] using found)
  rw [direct]
  have progress : (before.stack.frames.size == before.stack.frames.size - 1) = false :=
    beq_eq_false_iff_ne.mpr (by omega)
  have moved : (entered.stack.frames.size == before.stack.frames.size) = false :=
    beq_eq_false_iff_ne.mpr (by omega)
  simp only [request, ite_self, RvalueWP.actionPre_ok initialized, RvalueWP.actionPre_ok notEmpty,
    RvalueWP.actionPre_ok nextIndex, Bool.false_eq_true, ↓reduceIte, progress, moved,
    Option.isSome_some, Bool.true_and, Bool.false_and]
  exact success

/-- The canonical VC for an ordinary dispatch reports a preamble-span failure
at the state after the frame's locals identity has been issued. -/
theorem nestedCanonicalPushError (config : Config) (limits : ExecutionMachine.Limits)
    (before ready : State) (frame : MachineFrame) (loc : Location) (block : BasicBlock)
    (func : Operand) (dest : Place) (span : SpanRef) (remaining : Nat)
    (destination : RuntimeStackPlace Provenance) (operand : OpTy Provenance)
    (definition itemDef : DefId) (genericArgs : Array GenericArg) (fnInstance loadedInstance : CallInstance)
    (externAbi : X) (abi : Miri.ABI.FnAbi TyId) (body : LoadedBody)
    (post : Bool → State → Prop) (onError : StepError → State → Prop)
    (current : before.stack.currentFrame? = some frame)
    (pc : frame.location = .mir loc) (selected : frame.body.basicBlocks[loc.block]? = some block)
    (slot : block.statements[loc.statementIndex]? = none)
    (opcode : block.terminator.kind = .Call func #[] dest (some 1) .Unreachable .Normal span)
    (prepared : let checked := ExecutionMachine.withValidation config limits
      TerminatorMachine.beforeTerminatorWithChoice checked.terminators (checked.preemptionChoice ()) before =
        .ok () before)
    (indexed : (calls config limits).frameIndex before = .ok (before.stack.frames.size - 1) before)
    (active : (calls config limits).getFrame before = .ok frame before)
    (place : (calls config limits).evalPlace () dest false before = .ok destination ready)
    (read : (calls config limits).evalOperand () func ready = .ok operand ready)
    (signature : (calls config limits).functionSignature () operand.layout ready = .ok (0, externAbi) ready)
    (kind : (calls config limits).functionKind operand.layout.ty ready =
      .ok (.FnDef definition genericArgs) ready)
    (resolved : (calls config limits).resolve () definition genericArgs ready = .ok fnInstance ready)
    (item : (calls config limits).instanceKind fnInstance ready = .ok (.Item itemDef) ready)
    (computed : (calls config limits).fnAbiOfInstance () fnInstance #[] ready = .ok abi ready)
    (location : (calls config limits).requiresCallerLocation fnInstance ready = .ok false ready)
    (hDeinit : config.deinitMovedPlace = false)
    (hAccess : config.access.deinitMovedPlace = false)
    (ordinary : (calls config limits).isRustCall externAbi = false)
    (found : (calls config limits).findMirOrEvalFn () fnInstance abi #[] destination (some 1) .Unreachable ready =
      .ok (some (body, loadedInstance)) ready)
    (budget : limits.callDispatch = remaining + 1)
    (requires : (calls config limits).requiresCallerLocation loadedInstance ready = .ok false ready)
    (calleeAbi : (calls config limits).fnAbiOfInstance () loadedInstance #[] ready = .ok abi ready)
    (compatible : (calls config limits).sameConvention abi abi = true)
    (features : (calls config limits).checkTargetFeatures () loadedInstance ready = .ok () ready)
    (destinationOp : OpTy Provenance)
    (source : (calls config limits).placeToOp () destination ready = .ok destinationOp ready)
    (nonempty : ready.stack.frames.isEmpty = false)
    (machine : MachineHooks.MachineState K U) (identity : LocalsIdentity)
    (error : StepError)
    (fresh : config.lifecycle.freshLocalsIdentity ready.machine = (machine, identity))
    (spanRejected : config.lifecycle.preambleSpan body { ready with machine } =
      .error error { ready with machine })
    (classified : onError error { ready with machine }) :
    Triple (StepWP.OutcomeStep.step (hooks := ExecutionMachine.stepHooks config limits)
      (allowed := fun _ _ => True)) (· = before) post onError := by
  apply stepOfSelected config limits before frame loc block post onError current pc selected slot prepared
  have hCallDeinit : (calls config limits).deinitMovedPlace = false := by
    simp [calls, ExecutionMachine.callHooks, ExecutionCalls.make, ExecutionMachine.operandHooks,
      ExecutionMachine.withValidation, ExecutionMachine.deinitEnabled, hDeinit, hAccess]
  have evaluated := CallWP.evalNoArgsItem (calls config limits) () func dest ready ready ready ready ready ready ready
    ready operand externAbi definition genericArgs fnInstance itemDef abi false hCallDeinit read signature kind resolved
    item computed location
  simp only [CanonicalStepWP.selectedTerminatorPre, opcode, CallWP.callPre,
    RvalueWP.actionPre_ok indexed, RvalueWP.actionPre_ok active, RvalueWP.actionPre_ok place,
    RvalueWP.actionPre_ok evaluated, budget, ite_self]
  rw [CallDispatchWP.canonicalDispatchPre_succ (ExecutionMachine.withValidation config limits) limits
    () remaining _ _ onError ready hDeinit
    (by simp [ExecutionMachine.withValidation, ExecutionMachine.deinitEnabled, hDeinit, hAccess]) rfl]
  have issued :
      ((ExecutionMachine.withValidation (ExecutionMachine.withValidation config limits) limits).lifecycle
        |>.freshLocalsIdentity ready.machine) = (machine, identity) := fresh
  have rejected :
      ((ExecutionMachine.withValidation (ExecutionMachine.withValidation config limits) limits).lifecycle
        |>.preambleSpan body { ready with machine }) = .error error { ready with machine } := spanRejected
  simp only [CallDispatchWP.dispatchStepPre, Option.any_some, ite_self, RvalueWP.actionPre_ok item,
    RvalueWP.actionPre_ok found, CallDispatchWP.untuplePre, ordinary, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, CallWP.initStackFramePre,
    RvalueWP.actionPre_ok requires, bne_self_eq_false, RvalueWP.actionPre_ok calleeAbi, compatible,
    Bool.not_true, RvalueWP.actionPre_ok features, RvalueWP.actionPre_ok source,
    CallLifecycleWP.actionPre_pushRaw, CallLifecycleWP.pushRawPre, nonempty, Bool.and_false, issued]
  simpa only [RvalueWP.actionPre, rejected] using classified

/-- The ordinary by-value arm checks ABI compatibility, allocates the local
if needed, and copies the argument to the resolved destination. -/
theorem passArgumentCopy (config : Config) (limits : ExecutionMachine.Limits)
    (source : OpTy Provenance) (callerAbi calleeAbi : Miri.ABI.ArgAbi TyId) (calleeIndex : Nat)
    (localId : LocalId) (calleeTy : TyId) (dest : RuntimeStackPlace Provenance)
    (before checked live projected after : State) (post : Unit → State → Prop)
    (onError : StepError → State → Prop)
    (calleeLayout : (calleeTy == ((calls config limits).argLayout calleeAbi).ty) = true)
    (callerLayout : (source.layout.layout == ((calls config limits).argLayout callerAbi).layout) = true)
    (compatible : (calls config limits).checkArgumentCompat () callerAbi calleeAbi before = .ok true checked)
    (metadata : source.metadata.hasMeta = false)
    (storage : (calls config limits).storageLiveDyn () localId source.metadata checked = .ok () live)
    (place : (calls config limits).evalPlace () ⟨localId, #[]⟩ false live = .ok dest projected)
    (copied : (calls config limits).copyAllowTransmute () source dest projected = .ok () after)
    (success : post () after) :
    Triple (Call.passArgument (calls config limits) () (.Copy source) callerAbi calleeAbi
      calleeIndex ⟨localId, #[]⟩ calleeTy false) (· = before) post onError := by
  vcgen
  subst_vars
  simpa only [CallWP.passArgumentPre, FnArg.layout, FnArg.copyFnArg, bne, calleeLayout, callerLayout,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, metadata, Bool.false_and,
    RvalueWP.actionPre_ok compatible, RvalueWP.actionPre_ok storage, RvalueWP.actionPre_ok place,
    RvalueWP.actionPre_ok copied] using success

/-- ABI rejection uses the state left by the compatibility query, before
allocating or writing the argument destination. -/
theorem passArgumentAbiMismatch (config : Config) (limits : ExecutionMachine.Limits)
    (caller : FnArg Provenance) (callerAbi calleeAbi : Miri.ABI.ArgAbi TyId) (calleeIndex : Nat)
    (dest : Place) (calleeTy : TyId) (alreadyLive : Bool) (before checked : State)
    (post : Unit → State → Prop) (onError : StepError → State → Prop)
    (calleeLayout : (calleeTy == ((calls config limits).argLayout calleeAbi).ty) = true)
    (callerLayout : (caller.layout.layout == ((calls config limits).argLayout callerAbi).layout) = true)
    (compatible : (calls config limits).checkArgumentCompat () callerAbi calleeAbi before = .ok false checked)
    (rejected : onError (.undefinedBehavior s!"AbiMismatchArgument {calleeIndex}") checked) :
    Triple (Call.passArgument (calls config limits) () caller callerAbi calleeAbi
      calleeIndex dest calleeTy alreadyLive) (· = before) post onError := by
  vcgen
  subst_vars
  simpa only [CallWP.passArgumentPre, bne, calleeLayout, callerLayout,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, RvalueWP.actionPre_ok compatible]
    using rejected

/-- A mismatched caller-location contract rejects at the state returned by the
compiler query, before ABI lookup or a raw frame push. -/
theorem frameCallerLocationMismatch (config : Config) (limits : ExecutionMachine.Limits)
    (fnInstance : CallInstance) (body : LoadedBody) (abi : Miri.ABI.FnAbi TyId)
    (destination : RuntimeStackPlace Provenance) (cont : ReturnContinuation)
    (before queried : State) (post : State → Prop) (onError : StepError → State → Prop)
    (queriedLocation : (calls config limits).requiresCallerLocation fnInstance before = .ok true queried) :
    wp (Call.initStackFrame (calls config limits) () fnInstance body abi #[] false destination cont)
      (fun _ => post) onError before ↔
      onError (.undefinedBehavior "caller/callee #[track_caller] mismatch") queried := by
  rw [← CallWP.initStackFramePre_eq_wp]
  simp only [CallWP.initStackFramePre, RvalueWP.actionPre_ok queriedLocation]
  rfl

/-- Running out of caller operands reports UB before attempting to read the
caller ABI table. The selected callee ABI must already exist. -/
theorem ordinaryArgumentMissing (config : Config) (limits : ExecutionMachine.Limits)
    (callerAbis calleeAbis : Array (Miri.ABI.ArgAbi TyId)) (calleeAbi : Miri.ABI.ArgAbi TyId)
    (dest : Place) (ty : TyId) (before : State) (post : State → Prop) (onError : StepError → State → Prop)
    (selected : calleeAbis[0]? = some calleeAbi) :
    wp (Call.initOrdinaryArgument (calls config limits) () #[] callerAbis calleeAbis 0 0 dest ty)
      (fun _ => post) onError before ↔
      onError (.undefinedBehavior "calling a function with fewer arguments than it requires") before := by
  rw [← CallWP.ordinaryArgumentPre_eq_wp]
  simp only [CallWP.ordinaryArgumentPre, selected, Array.getElem?_empty]

/-- Successful completion of a frame with an indirect return place includes
return protection, restoration of the preamble span and publication. -/
theorem frameFinishIndirect (config : Config) (limits : ExecutionMachine.Limits)
    (body : Body) (abi : Miri.ABI.FnAbi TyId) (destination : MPlaceTy Provenance)
    (preamble returnSpan : SpanRef) (before spanRead inReturn checked afterProtect restored initialized done : State)
    (post : State → Prop) (onError : StepError → State → Prop)
    (span : (calls config limits).localSpan body 0 before = .ok returnSpan spanRead)
    (returnLocation : Call.setSpan (calls config limits) returnSpan spanRead = .ok () inReturn)
    (compatible : (calls config limits).checkArgumentCompat () ((calls config limits).abiReturn abi)
      ((calls config limits).abiReturn abi) inReturn = .ok true checked)
    (protect : (calls config limits).protectArgument () destination checked = .ok () afterProtect)
    (restore : Call.setSpan (calls config limits) preamble afterProtect = .ok () restored)
    (initializedFrame : (calls config limits).afterFrameInit () restored = .ok () initialized)
    (publish : (calls config limits).pushDone () initialized = .ok () done) :
    wp (Call.finishFrameInit (calls config limits) () body abi abi #[] false #[]
      ⟨.indirect destination.mplace, destination.layout⟩ preamble (0, 0))
      (fun _ => post) onError before ↔ post done := by
  rw [← RvalueWP.actionPre_eq_wp, ← CallWP.finishFramePre_eq_actionPre]
  simp only [CallWP.finishFramePre, CallWP.setSpanPre_eq_actionPre,
    RvalueWP.actionPre_ok span, RvalueWP.actionPre_ok returnLocation, RvalueWP.actionPre_ok compatible,
    RvalueWP.actionPre_ok protect, RvalueWP.actionPre_ok restore]
  simp [RvalueWP.actionPre_ok initializedFrame, RvalueWP.actionPre_ok publish]

/-- A failing argument traversal restores the caller's retag mode in the
state returned to its error continuation. Other effects of the traversal
are taken from the actual failure state. -/
theorem frameArgumentsRestoreOnError (config : Config) (limits : ExecutionMachine.Limits)
    (body : Body) (args : Array (FnArg Provenance))
    (callerAbis calleeAbis : Array (Miri.ABI.ArgAbi TyId))
    (before failed : State) (tracker afterTracker : MachineHooks.BorrowState) (error : StepError)
    (post : (Nat × Nat) → State → Prop) (onError : StepError → State → Prop)
    (tracking : before.machine.borrowTracker = some tracker)
    (failure : Call.initFrameArgumentsBody (calls config limits) () body false none args callerAbis calleeAbis
      { before with machine.borrowTracker := some { tracker with retagMode := .FnEntry } } =
        .error error failed)
    (failedTracking : failed.machine.borrowTracker = some afterTracker) :
    wp (Call.initFrameArguments (calls config limits) () body false none args callerAbis calleeAbis) post onError before ↔
      onError error
        { failed with machine.borrowTracker := some { afterTracker with retagMode := tracker.retagMode } } := by
  rw [← RvalueWP.actionPre_eq_wp, CallWP.canonicalFrameArgumentsPre]
  simp only [RvalueWP.retagModePre, RvalueWP.retagModePullback, tracking, RvalueWP.actionPre, failure]
  change (match failed.machine.borrowTracker with
    | none => onError (.invalidProgram "borrow tracker removed during retag mode scope") failed
    | some tracked => onError error
        { failed with machine.borrowTracker := some { tracked with retagMode := tracker.retagMode } }) ↔ _
  rw [failedTracking]

/-- A closure self argument sharing the variadic slot rejects after
diagnostics and layout lookup for the selected local. -/
theorem closureVariadicArgumentConflict (config : Config) (limits : ExecutionMachine.Limits)
    (body : Body) (args : Array (FnArg Provenance)) (callerAbis calleeAbis : Array (Miri.ABI.ArgAbi TyId))
    (before spanRead located queried : State) (span : SpanRef) (layout : LocalLayout)
    (post : (Nat × Nat) → State → Prop) (onError : StepError → State → Prop)
    (count : body.argumentCount = 1)
    (foundSpan : (calls config limits).localSpan body 1 before = .ok span spanRead)
    (setLocation : Call.setSpan (calls config limits) span spanRead = .ok () located)
    (foundLayout : (calls config limits).localLayout () 1 located = .ok layout queried) :
    wp (Call.initFrameArgumentsBody (calls config limits) () body true (some 1) args callerAbis calleeAbis)
      post onError before ↔
      onError (.invalidProgram "special closure argument conflict") queried := by
  rw [← RvalueWP.actionPre_eq_wp, ← CallWP.frameArgumentsByLocalPre_eq_body
    (scope := CallWP.canonicalRetagPullback (ExecutionMachine.withValidation config limits) limits ())]
  simp [count, CallWP.frameArgumentsByLocalPre, CallWP.frameArgumentStepPre, CallWP.closureSelfPre,
    CallWP.setSpanPre_eq_actionPre, RvalueWP.actionPre_ok foundSpan, RvalueWP.actionPre_ok setLocation,
    RvalueWP.actionPre_ok foundLayout]

/-- Spread ABI validation observes the state after the tuple local was made
live and its fields were queried. -/
theorem spreadFieldMissingCalleeAbi (config : Config) (limits : ExecutionMachine.Limits)
    (body : Body) (before spanRead located queried live fieldsRead : State)
    (span : SpanRef) (layout : LocalLayout) (fieldTy : TyId)
    (post : (Nat × Nat) → State → Prop) (onError : StepError → State → Prop)
    (count : body.argumentCount = 1) (spread : body.spreadArgument = some 1)
    (foundSpan : (calls config limits).localSpan body 1 before = .ok span spanRead)
    (setLocation : Call.setSpan (calls config limits) span spanRead = .ok () located)
    (foundLayout : (calls config limits).localLayout () 1 located = .ok layout queried)
    (storage : (calls config limits).storageLiveDyn () 1 .none queried = .ok () live)
    (fields : (calls config limits).tupleFields layout.ty live = .ok #[fieldTy] fieldsRead) :
    wp (Call.initFrameArgumentsBody (calls config limits) () body false none #[] #[] #[])
      post onError before ↔ onError (.invalidProgram "missing spread callee ABI") fieldsRead := by
  rw [← RvalueWP.actionPre_eq_wp, ← CallWP.frameArgumentsByLocalPre_eq_body
    (scope := CallWP.canonicalRetagPullback (ExecutionMachine.withValidation config limits) limits ())]
  simp [count, spread, CallWP.frameArgumentsByLocalPre, CallWP.frameArgumentStepPre,
    CallWP.setSpanPre_eq_actionPre, CallWP.spreadFieldsPre, CallWP.atPre,
    RvalueWP.actionPre_ok foundSpan, RvalueWP.actionPre_ok setLocation, RvalueWP.actionPre_ok foundLayout,
    RvalueWP.actionPre_ok storage, RvalueWP.actionPre_ok fields]

#print axioms spreadFieldMissingCalleeAbi

/-- A failed second variadic copy reports the failure state after restoring
the entry mode, with the first variadic argument already allocated and copied. -/
theorem variadicCopyRestoresRetagMode (config : Config) (limits : ExecutionMachine.Limits)
    (body : Body) (firstArg arg : FnArg Provenance) (firstAbi abi : Miri.ABI.ArgAbi TyId)
    (before spanRead located queried live evaluated forced firstAllocated firstCopied allocated failed : State)
    (span : SpanRef) (layout : LocalLayout) (dest : RuntimeStackPlace Provenance)
    (mplace firstVararg vararg : MPlaceTy Provenance) (tracker failedTracker : MachineHooks.BorrowState)
    (error : StepError) (post : (Nat × Nat) → State → Prop) (onError : StepError → State → Prop)
    (count : body.argumentCount = 1)
    (foundSpan : (calls config limits).localSpan body 1 before = .ok span spanRead)
    (setLocation : Call.setSpan (calls config limits) span spanRead = .ok () located)
    (foundLayout : (calls config limits).localLayout () 1 located = .ok layout queried)
    (storage : (calls config limits).storageLiveDyn () 1 .none queried = .ok () live)
    (eval : (calls config limits).evalPlace () ⟨1, #[]⟩ false live = .ok dest evaluated)
    (force : (calls config limits).forceAllocation () dest evaluated = .ok mplace forced)
    (tracking : forced.machine.borrowTracker = some tracker)
    (firstAlloc : (calls config limits).allocateStack () firstArg.copyFnArg.layout
      { forced with machine.borrowTracker := some { tracker with retagMode := .None } } =
        .ok firstVararg firstAllocated)
    (firstCopy : (calls config limits).copyToMemory () firstArg.copyFnArg firstVararg firstAllocated =
      .ok () firstCopied)
    (alloc : (calls config limits).allocateStack () arg.copyFnArg.layout firstCopied = .ok vararg allocated)
    (copy : (calls config limits).copyToMemory () arg.copyFnArg vararg allocated = .error error failed)
    (trackedFailure : failed.machine.borrowTracker = some failedTracker)
    (hDeinit : config.deinitMovedPlace = false)
    (hAccess : config.access.deinitMovedPlace = false)
    (hFirst : match firstArg with | .InPlace _ (some _) => False | _ => True)
    (hArg : match arg with | .InPlace _ (some _) => False | _ => True) :
    wp (Call.initFrameArgumentsBody (calls config limits) () body false (some 1) #[firstArg, arg] #[firstAbi, abi] #[])
      post onError before ↔
      onError error
        { failed with machine.borrowTracker := some { failedTracker with retagMode := tracker.retagMode } } := by
  rw [← RvalueWP.actionPre_eq_wp, ← CallWP.frameArgumentsByLocalPre_eq_body
    (scope := CallWP.canonicalRetagPullback (ExecutionMachine.withValidation config limits) limits ())]
  have hCallDeinit : (calls config limits).deinitMovedPlace = false := by
    simp [calls, ExecutionMachine.callHooks, ExecutionCalls.make, ExecutionMachine.operandHooks,
      ExecutionMachine.withValidation, ExecutionMachine.deinitEnabled, hDeinit, hAccess]
  have range : List.range' 0 2 = [0, 1] := rfl
  rcases firstArg with op1 | ⟨p1, _ | _⟩
  all_goals try contradiction
  all_goals rcases arg with op2 | ⟨p2, _ | _⟩
  all_goals try contradiction
  all_goals
    simp only [FnArg.copyFnArg] at firstAlloc firstCopy alloc copy
    simp [count, range, CallWP.frameArgumentsByLocalPre, CallWP.frameArgumentStepPre, CallWP.setSpanPre_eq_actionPre,
      CallWP.vaListPre, CallWP.collectVarargsPre, CallWP.atPre, CallWP.canonicalRetagPullback,
      RvalueWP.actionPre_ok foundSpan, RvalueWP.actionPre_ok setLocation, RvalueWP.actionPre_ok foundLayout,
      RvalueWP.actionPre_ok storage, RvalueWP.actionPre_ok eval, RvalueWP.actionPre_ok force,
      RvalueWP.retagModePullback, tracking, CallWP.allocateVarargsPre, hCallDeinit, FnArg.copyFnArg,
      RvalueWP.actionPre_ok firstAlloc, RvalueWP.actionPre_ok firstCopy, RvalueWP.actionPre_ok alloc]
    simp only [RvalueWP.actionPre, copy]
    change (match failed.machine.borrowTracker with
      | none => onError (.invalidProgram "borrow tracker removed during retag mode scope") failed
      | some tracked => onError error
          { failed with machine.borrowTracker := some { tracked with retagMode := tracker.retagMode } }) ↔ _
    rw [trackedFailure]

#print axioms variadicCopyRestoresRetagMode

#print axioms closureVariadicArgumentConflict

#print axioms frameArgumentsRestoreOnError

#print axioms frameCallerLocationMismatch
#print axioms ordinaryArgumentMissing
#print axioms frameFinishIndirect

#print axioms callDestinationFailure
#print axioms callDispatchExhaustion
#print axioms tailCallRootFailure
#print axioms callDirectItem
#print axioms nestedCanonicalPushError
#print axioms passArgumentCopy
#print axioms passArgumentAbiMismatch

end MiriTests.Verification.CallWP
