-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Shape

/-! An ordered destruction program. A member is selected by ordinal.
An array loop counts down from its declared extent, or from the
descriptor's live length when the count is `none`. -/
namespace Vive.C.Resources

inductive Plan where
  | done
  | link (key : Nat)
  | owner
  | nullable (key : Path) (full : Nat) (chosen : Plan)
  | branch (tag start : Nat) (chosen next : Plan)
  | member (position : Nat) (value : Plan)
  | then_ (first second : Plan)
  | array (count : Option Nat) (elem : Plan)
  | cell (cast : Option String) (elem : Plan)
  | store (kind : Kind) (cast : Option String) (value : Plan)
  deriving Repr,DecidableEq,Inhabited

def Plan.followedBy (p q : Plan) :=
  if q = .done then p else if p = .done then q else .then_ p q

def Plan.field (i : Nat) (p : Plan) := if p = .done then Plan.done else .member i p
def Plan.repeat (n : Option Nat) (p : Plan) := if p = .done then Plan.done else .array n p

def Plan.arm (p : Plan) (tag start : Nat) (fallback : Plan) :=
  if p = .done then fallback else .branch tag start p fallback

def Plan.guardType (elem : Plan) (ty : String) (visit : Bool) :=
  if visit || decide (elem ≠ .done) then some ty else none

mutual
def Shape.plan : Shape → Plan
  | .link key _ => .link key
  | .word | .atom .. => .done
  | .owner => .owner
  | .product fields | .fixed fields => fields.plan 0
  | .nullable key tag row => .nullable key tag (row.plan 0)
  | .tagged xs => xs.choose 0 0
  | .array n t => .repeat (some n) t.plan
  | .arrayPrefix _ t => .repeat none t.plan
  | .cell cast visit t => .cell (t.plan.guardType cast visit) t.plan
  | .store kind cast visit t => .store kind (t.plan.guardType cast visit) t.plan

def Shapes.choose : Shapes → Nat → Nat → Plan
  | .nil,_,_ => .done
  | .cons t ts,tag,start => t.plan.arm tag start (ts.choose (tag+1) (start+t.width))

def Shapes.plan : Shapes → Nat → Plan
  | .nil, _ => .done
  | .cons t ts,i => (ts.plan (i+1)).followedBy (.field i t.plan)
end

end Vive.C.Resources
