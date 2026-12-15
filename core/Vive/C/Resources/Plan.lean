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
  | .product fields | .fixed fields => fields.collect 0 []
  | .nullable key tag row => .nullable key tag (row.collect 0 [])
  | .tagged xs => xs.choose 0 0
  | .array n t => .repeat (some n) t.plan
  | .arrayPrefix _ t => .repeat none t.plan
  | .cell cast visit t => .cell (t.plan.guardType cast visit) t.plan
  | .store kind cast visit t => .store kind (t.plan.guardType cast visit) t.plan

def Shapes.choose : Shapes → Nat → Nat → Plan
  | .nil,_,_ => .done
  | .cons t ts,tag,start => t.plan.arm tag start (ts.choose (tag+1) (start+t.width))

/-- Retain only fields with work and run them in reverse declaration order. -/
def Shapes.collect : Shapes → Nat → List Plan → Plan
  | .nil, _, rev => rev.foldl Plan.followedBy .done
  | .cons t ts,i,rev =>
    let p := Plan.field i t.plan
    ts.collect (i+1) (if p = .done then rev else p :: rev)
end

abbrev Shapes.plan (ts : Shapes) (i : Nat) := ts.collect i []

end Vive.C.Resources
