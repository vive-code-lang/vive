-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.Requirements.Structural
import Vive.Core.IR.Operation
import Vive.Core.IR.ObjectQueries

/-! A type operation reduces to obligations on the parameters it actually observes. -/
namespace Vive.Core.Requirements

inductive Property where
  | dispose | mobile | sharedElement | key | order | duplicate | forget | cObject | integer
  deriving BEq, DecidableEq, Inhabited, Repr, Hashable

/-- Appending fills vacancies. Overwriting an initialized range also forgets
    its previous elements, even if the source and destination overlap. -/
def bulkUses : Op → Option (Nat × List Property)
  | .copyWithin dst .. | .copyFromSlice dst .. => some (dst,[.duplicate,.forget])
  | .extendWithin dst .. | .appendSlice dst .. => some (dst,[.duplicate])
  | _ => none

def Property.name : Property → String
  | .duplicate => "copy"
  | .forget => "forget"
  | .dispose => "dispose"
  | .mobile => "mobile"
  | .sharedElement => "sharedElement"
  | .key => "key"
  | .order => "ord"
  | .cObject => "cObject"
  | .integer => "integer"

private def keyParams (records : List Record) (ordered : Bool) (ty : Ty) : Option (List String) :=
  ty.collectParams fun
    | .word | .octet | .integer _ | .owner => some (.done [])
    | .var n => some (.done [n])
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
    | .var n => some (.done [n])
    | t => if t.intDomain?.isSome then some (.done []) else none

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

def Property.check (k : Property) (records : List Record) (t : Ty) : Result Unit :=
  unless (k.parameters records t).isSome do throw (k.refusal t)

def bounds (d : Proc) : List (Property × String) :=
  d.keyParams.map (.key, ·) ++ d.orderParams.map (.order, ·)

/-- Enforce author-declared bounds wherever a type tuple is chosen, including
    a concrete default whose specialized signature has erased the parameters. -/
def checkArguments (rs : List Record) (d : Proc) (bindings : List (String × Ty)) : Result Unit :=
  (bounds d).forM fun (k,n) => k.check rs ((Ty.var n).subst bindings)

/-- A named application with its remaining type arguments in the caller's scope. -/
structure Application where
  name : String
  types : List Ty
  deriving DecidableEq, Inhabited, Repr, Hashable

def Application.subst (a : Application) (bindings : List (String × Ty)) : Application :=
  {a with types := a.types.map (·.subst bindings)}

inductive Predicate where
  | property (kind : Property) (type : Ty)
  | binding (method : String) (types : List Ty)
  | workerSafe (call : Application)
  | isolated (call : Application)
  | restricted (call : Application) (policy : Effects.Policy)
  | sharedBank (call : Application) (position : Nat)
  | disposeOnFault (call : Application) (type : Ty)
  /-- Padding depends on the full substituted layout, including sibling fields. -/
  | bytePlain (type : Ty)
  deriving DecidableEq, Inhabited, Repr, Hashable

/-- A mandatory resident keeps the fault condition itself. A structurally
    disposable resident needs the condition only on its disposable parameters. -/
def guardedResidents (records : List Record) (t : Ty) : List Ty :=
  (Property.dispose.parameters records t).elim [t] (·.map Ty.var)

def Predicate.subst (bindings : List (String × Ty)) : Predicate → Predicate
  | .property kind type => .property kind (type.subst bindings)
  | .bytePlain ty => .bytePlain (ty.subst bindings)
  | .binding name types => .binding name (types.map (·.subst bindings))
  | .workerSafe call => .workerSafe (call.subst bindings)
  | .isolated call => .isolated (call.subst bindings)
  | .restricted call policy => .restricted (call.subst bindings) policy
  | .sharedBank call i => .sharedBank (call.subst bindings) i
  | .disposeOnFault call ty => .disposeOnFault (call.subst bindings) (ty.subst bindings)

end Vive.Core.Requirements
