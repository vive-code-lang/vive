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
  /-- Compare the newest member first so equality walks the accumulated
      prefix with a tail call, regardless of the number of active fields. -/
  | after (last first : Plan)
  | array (count : Option Nat) (elem : Plan)
  | cell (cast : Option String) (elem : Plan)
  | store (kind : Kind) (cast : Option String) (value : Plan)
  deriving Repr,DecidableEq,Inhabited

def Plan.followedBy (p q : Plan) :=
  if q = .done then p else if p = .done then q else .after q p

def Plan.field (i : Nat) (p : Plan) := if p = .done then Plan.done else .member i p
def Plan.repeat (n : Option Nat) (p : Plan) := if p = .done then Plan.done else .array n p

def Plan.arm (p : Plan) (tag start : Nat) (fallback : Plan) :=
  if p = .done then fallback else .branch tag start p fallback

def Plan.guardType (elem : Plan) (ty : String) (visit : Bool) :=
  if visit || decide (elem ≠ .done) then some ty else none

def Plan.place (p : Plan) (i : Nat) (start : Option Nat) (later : Plan) :=
  match start with
  | some offset => p.arm i offset later
  | none => later.followedBy (.field i p)

mutual
def Shape.plan : Shape → Plan
  | .link key _ => .link key
  | .word | .atom .. => .done
  | .owner => .owner
  | .product fields | .fixed fields => fields.collect 0 none []
  | .nullable key tag row => .nullable key tag (row.collect 0 none [])
  | .tagged xs => xs.collect 0 (some 0) []
  | .array n t => .repeat (some n) t.plan
  | .arrayPrefix _ t => .repeat none t.plan
  | .cell cast visit t => .cell (t.plan.guardType cast visit) t.plan
  | .store kind cast visit t => .store kind (t.plan.guardType cast visit) t.plan

/-- Retain only active arms or fields. Later fields run first. For a
    variant, the offset counts every earlier payload, including inactive ones. -/
def Shapes.collect : Shapes → Nat → Option Nat → List (Plan → Plan) → Plan
  | .nil,_,_,rev => rev.foldl (fun out f => f out) .done
  | .cons t ts,i,start,rev =>
    let p := t.plan
    ts.collect (i+1) (start.map (· + t.width)) (if p = .done then rev else p.place i start :: rev)
end

abbrev Shapes.plan (ts : Shapes) (i : Nat) := ts.collect i none []
abbrev Shapes.choose (ts : Shapes) (tag start : Nat) := ts.collect tag (some start) []

end Vive.C.Resources
