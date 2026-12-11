-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ProcInstance
import Vive.Core.IR.ResourceEffect

/-! Predicates describe the remaining requirements on a procedure and its type arguments. -/
namespace Vive.Core.Requirements

inductive Property where
  | dispose | mobile | sharedElement | key | order | duplicate | forget | cObject | integer
  deriving BEq, DecidableEq, Inhabited, Repr, Hashable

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

def Property.ofName? (name : String) : Option Property :=
  [Property.duplicate, .forget, .dispose, .mobile, .sharedElement, .key, .order, .cObject, .integer].find?
    (·.name == name)

theorem Property.ofName?_name (p : Property) : ofName? p.name = some p := by
  cases p <;> decide

inductive Predicate where
  | property (kind : Property) (type : Ty)
  | binding (call : ProcInstance)
  | workerSafe (call : ProcInstance)
  | isolated (call : ProcInstance)
  | restricted (call : ProcInstance) (policy : Effects.Policy)
  | sharedBank (call : ProcInstance) (position : Nat)
  | disposeOnFault (call : ProcInstance) (type : Ty)
  /-- Padding depends on the full substituted layout, including sibling fields. -/
  | bytePlain (type : Ty)
  deriving DecidableEq, Inhabited, Repr, Hashable

/-- Transform the value types and procedure applications in a requirement. -/
@[inline] def Predicate.map (type : Ty → Ty) (call : ProcInstance → ProcInstance) : Predicate → Predicate
  | .property kind ty => .property kind (type ty)
  | .bytePlain ty => .bytePlain (type ty)
  | .binding app => .binding (call app)
  | .workerSafe app => .workerSafe (call app)
  | .isolated app => .isolated (call app)
  | .restricted app policy => .restricted (call app) policy
  | .sharedBank app i => .sharedBank (call app) i
  | .disposeOnFault app ty => .disposeOnFault (call app) (type ty)

def Predicate.subst (bindings : List (String × Ty)) (goal : Predicate) : Predicate :=
  goal.map (·.subst bindings) (·.subst bindings)

end Vive.Core.Requirements
