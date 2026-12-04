-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Shape

/-! An ordered destruction program. A member is selected by ordinal,
and an array loop counts backward from its declared extent. The
expected program follows the logical type’s destruction order. -/
namespace Vive.C.Resources

inductive Plan where
  | done
  | owner
  | member (position : Nat) (value : Plan)
  | then_ (first second : Plan)
  | array (count : Nat) (elem : Plan)
  | store (kind : Kind) (cast : Option String) (value : Plan)
  deriving Repr,DecidableEq,Inhabited

def Plan.followedBy (p q : Plan) :=
  if q = .done then p else if p = .done then q else .then_ p q

def Plan.field (i : Nat) (p : Plan) := if p = .done then Plan.done else .member i p
def Plan.repeat (n : Nat) (p : Plan) := if p = .done then Plan.done else .array n p

def Plan.guardType (elem : Plan) (ty : String) (visit : Bool) :=
  if visit || decide (elem ≠ .done) then some ty else none

mutual
def Shape.plan : Shape → Plan
  | .word => .done
  | .owner => .owner
  | .product fields => fields.plan 0
  | .array n t => .repeat n t.plan
  | .store kind cast visit t => .store kind (t.plan.guardType cast visit) t.plan

def Shapes.plan : Shapes → Nat → Plan
  | .nil, _ => .done
  | .cons t ts,i => (ts.plan (i+1)).followedBy (.field i t.plan)
end

end Vive.C.Resources
