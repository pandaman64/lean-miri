import Miri.Input.CompilerProviders
import Miri.Input.CompilerDiscriminantFacts
import Miri.Interpreter.CompilerExecutionProviders
import Miri.Interpreter.ExecutionScalar
import Miri.Interpreter.ExecutionLeaves

/-! Direct scalar/discriminant compiler providers. Canonical query identities
select result types; physical null/provenance checks remain actual operations.
-/
namespace Miri.Input.CompilerScalarLeaves
open Miri.ABI Miri.Interpreter Miri.Memory
private def lift (value : Except String A) : EStateM StepError S A :=
  match value with | .ok value => pure value | .error e => throw (.unsupported e)
private def physical (value : Except StepError A) : EStateM StepError S A :=
  match value with | .ok value => pure value | .error e => throw e

def boolLayout (p : CompilerProviders.Prepared) (_ : C) : EStateM StepError S LocalLayout :=
  lift (p.primitiveLayout "bool")

def runtimeChecks (p : CompilerProviders.Prepared) (_ : C) (kind : MIR.RuntimeChecks) :
    EStateM StepError S Bool :=
  lift (CompilerIntrinsicFacts.runtimeChecks p.intrinsics kind)

def scalar (p : CompilerProviders.Prepared) : ExecutionScalar.Leaves S C :=
  let context := p.lifecycle.calls.symbols.facts.context
  { classify := fun _ ty => physical (CompilerExecutionProviders.scalarClass context ty)
    boolLayout := fun _ => lift (context.primitiveLayout "bool")
    orderingLayout := fun _ => lift context.orderingLayout
    overflowLayout := fun _ element => lift (context.runtime.overflowTupleLayout element |>.mapError toString)
    metadataLayout := fun _ ty => physical (CompilerExecutionProviders.metadataLayout context ty)
    unitLayout := fun _ => lift (CompilerFacts.unitLayout context) }

theorem classify_signedInteger
    {S C : Type} (p : CompilerProviders.Prepared) (choice : C) (ty : TypeId) (state : S)
    (value : TypeNode) (kind : Miri.MIR.IntegerKind)
    (nodeEq : p.lifecycle.calls.symbols.facts.context.runtime.node ty = .ok value)
    (shape : value.shapeKind = .int)
    (signed : value.shapeMetadata.signedKind = some (.known kind))
    (isSigned : kind.signed = true) :
    (scalar p).classify choice ty state = .ok (.integer kind) state := by
  unfold scalar physical
  have classified := CompilerExecutionProviders.scalarClass_signedInteger
    p.lifecycle.calls.symbols.facts.context ty value kind nodeEq shape signed isSigned
  simp [classified, pure, EStateM.pure]

theorem overflowLayout_found
    {S C : Type} (p : CompilerProviders.Prepared) (choice : C)
    (element tuple : LocalLayout) (state : S)
    (found : p.lifecycle.calls.symbols.facts.context.runtime.overflowTupleLayout element =
      .ok tuple) :
    (scalar p).overflowLayout choice element state = .ok tuple state := by
  unfold scalar lift
  simp [found, Except.mapError, pure, EStateM.pure]

def discriminant (p : CompilerProviders.Prepared)
    (scalarMayBeNull : C → Scalar Provenance → RvalueM S Bool) :
    ExecutionLeaves.Discriminant S C :=
  let context := p.lifecycle.calls.symbols.facts.context
  { discriminantLayout := fun _ ty => lift (CompilerDiscriminantFacts.discriminantLayout context ty)
    tagLayout := fun _ tag => lift (CompilerDiscriminantFacts.tagLayout context tag)
    discriminantValue := fun _ ty index => lift (CompilerDiscriminantFacts.discriminantValue context ty index)
    variantForDiscriminant := fun _ ty bits => lift (CompilerDiscriminantFacts.variantForDiscriminant context ty bits)
    adtVariantCount := fun _ ty => lift (CompilerDiscriminantFacts.adtVariantCount context ty)
    scalarMayBeNull := scalarMayBeNull }
end Miri.Input.CompilerScalarLeaves
