-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.Requirements.Types
import Vive.Core.Requirements.Structural
import Vive.Core.IR.Operation
import Vive.Core.IR.ObjectQueries

/-! A type operation reduces to obligations on the parameters it actually observes. -/
namespace Vive.Core.Requirements

/-- Appending fills vacancies. Overwriting an initialized range also forgets
    its previous elements, even if the source and destination overlap. -/
def bulkUses : Op → Option (Nat × List Property)
  | .copyWithin dst .. | .copyFromSlice dst .. | .fillRange dst (some _) .. => some (dst,[.duplicate,.forget])
  | .extendWithin dst .. | .appendSlice dst .. | .fillRange dst none .. => some (dst,[.duplicate])
  | _ => none

private def keyParams (records : List Record) (ordered : Bool) (ty : Ty) : Option (List String) :=
  ty.collectParams fun
    | .word | .octet | .integer _ | .owner => some .done
    | .var n => some (.parameter n)
    | .named name args => do
      let r ← records.find? (·.name == name)
      guard r.cases.isEmpty
      if r.hasOrderProjection then
        guard ordered
        return .fields (r.orderFieldsAt args)
      guard (!r.isResource && !r.isHostOwned)
      return .fields (r.fieldsAt args)
    | _ => none

def Property.parameters (records : List Record) : Property → Ty → Option (List String)
  | .duplicate => Ty.useParams records .duplicate
  | .forget => Ty.useParams records .forget
  | .dispose => Ty.dropParams records
  | .mobile => Ty.collectParams (ThreadAccess.transfer.step records)
  | .sharedElement => Ty.useParams records .share
  | .key => keyParams records false
  | .order => keyParams records true
  | .cObject => ObjectShape.parametersOf records
  | .integer => Ty.collectParams fun
    | .var n => some (.parameter n)
    | t => if t.intDomain?.isSome then some .done else none
  | .floating => Ty.collectParams fun
    | .var n => some (.parameter n)
    | .fp _ => some .done
    | _ => none

def Property.refusal (k : Property) (t : Ty) : String :=
  let name := t.spelling
  match k with
  | .duplicate => s!"'{name}' does not permit copying"
  | .forget => s!"'{name}' requires explicit transfer or disposal"
  | .dispose => s!"'{name}' has no implicit disposer. Consume or transfer the resource first."
  | .mobile => s!"'{name}' is not mobile"
  | .cObject => s!"'{name}' has no C object representation"
  | .sharedElement => s!"'{name}' cannot be shared across workers"
  | .key => s!"'{name}' does not satisfy the key bound"
  | .order => s!"'{name}' does not satisfy the order bound"
  | .integer => s!"'{name}' is not an integer type"
  | .floating => s!"'{name}' is not a floating type. Use f32 or f64"

def Property.check (k : Property) (records : List Record) (t : Ty) : Result Unit :=
  unless (k.parameters records t).isSome do throw (k.refusal t)

def propertyOf : TypeBound → Property
  | .key => .key
  | .order => .order
  | .integer => .integer
  | .floating => .floating

def bounds (d : Proc) := d.bounds.map fun (k,n) => (propertyOf k,n)

/-- Enforce author-declared bounds wherever a type tuple is chosen, including
    a concrete default whose specialized signature has erased the parameters. -/
def checkArguments (rs : List Record) (d : Proc) (bindings : List (String × Ty)) : Result Unit :=
  (bounds d).forM fun (k,n) => k.check rs ((Ty.var n).subst bindings)

/-- A mandatory resident keeps the fault condition itself. A structurally
    disposable resident needs the condition only on its disposable parameters. -/
def guardedResidents (records : List Record) (t : Ty) : List Ty :=
  (Property.dispose.parameters records t).elim [t] (·.map Ty.var)

end Vive.Core.Requirements
