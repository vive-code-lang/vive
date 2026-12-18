-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Structural
import Vive.Core.Requirements.Types

/-! The component types required to justify a structural property. -/
namespace Vive.Core.Requirements

@[inline] def keyStep (ordered : Bool) (records : List Record) : Ty → Option ParamStep
  | .word | .octet | .integer _ | .owner => some .done
  | .var n => some (.parameter n)
  | .named name args => do
    let r ← findDecl? records Record.name name
    guard r.cases.isEmpty
    if r.hasOrderProjection then
      guard ordered
      return .fields (r.orderFieldsAt args)
    guard (!r.isResource && !r.isHostOwned)
    return .fields (r.fieldsAt args)
  | _ => none

/-- Local C representation obligations. Constructing the layout also
    requires a finite tree of representable fields. -/
@[inline] def objectStep (records : List Record) : Ty → Option ParamStep
  | .var n => some (.parameter n)
  | .array _ t => some (.follow [t])
  | .named name args => do
    let r ← findDecl? records Record.name name
    guard r.reprC
    return .fields (r.fieldsAt args)
  | t => if t.isScalar then some .done else none

/-- The first step of a type requirement. Generic inference and typing
    follow these same component types. -/
@[inline] def Property.step : Property → List Record → Ty → Option ParamStep
  | .duplicate => fun rs => ValueUse.duplicate.step (findDecl? rs Record.name)
  | .forget => fun rs => ValueUse.forget.step (findDecl? rs Record.name)
  | .dispose => Ty.dropStep
  | .mobile => ThreadAccess.transfer.step
  | .sharedElement => ThreadAccess.share.step
  | .key => keyStep false
  | .order => keyStep true
  | .cObject => objectStep
  | .integer => fun _ => fun
    | .var n => some (.parameter n)
    | t => if t.intDomain?.isSome then some .done else none
  | .floating => fun _ => fun
    | .var n => some (.parameter n)
    | .fp _ => some .done
    | _ => none

def Property.children (rs : List Record) (k : Property) : Ty → Option (List Ty)
  | .var _ => some []
  | t => (ParamStep.expand (k.step rs t)).toOption

theorem Property.children_eq (k : Property) (rs : List Record) (t : Ty) :
    k.children rs t = (ParamStep.children (k.step rs) t).toOption := by
  cases t <;> first | rfl | cases k <;> rfl

end Vive.Core.Requirements
