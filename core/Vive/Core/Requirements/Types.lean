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

inductive Predicate where
  | property (kind : Property) (type : Ty)
  | binding (method : String) (types : List Ty)
  | workerSafe (call : ProcInstance)
  | isolated (call : ProcInstance)
  | restricted (call : ProcInstance) (policy : Effects.Policy)
  | sharedBank (call : ProcInstance) (position : Nat)
  | disposeOnFault (call : ProcInstance) (type : Ty)
  /-- Padding depends on the full substituted layout, including sibling fields. -/
  | bytePlain (type : Ty)
  deriving DecidableEq, Inhabited, Repr, Hashable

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
