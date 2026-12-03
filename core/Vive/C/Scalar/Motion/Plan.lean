-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Schedule
import Vive.C.Scalar.Motion.Bindings
import Vive.C.Scalar.Motion.Alternates
import Vive.C.Scalar.Peeling.Plan
import Vive.C.Scalar.Scope.Frames

/-! The ordinary control point for a motion block and the facts
    needed there. The validator checks each proposed transition
    against the actual pair of parsed statements. -/
namespace Vive.C.Scalar.Motion

def Need.expand (n : Need) (want : Option Expr) (e : Expr) : Expr :=
  if want = some e then e else match e with
  | .load (.outer key) =>
    match n.previous key fun _ => true with
    | some m => n.projection want m
    | none => e
  | _ => e

def Need.body (n : Need) (want : Option Expr) : Fragment → Fragment
  | ⟨[],[.assign d e],l⟩ => ⟨[],[.assign d (n.expand want e)],l⟩
  | f => f

def Need.block (n : Need) (dest : Block) : Block → Block
  | .transfer f => .transfer (n.body (wanted dest) f)
  | other => other

abbrev Established (w : Worker) (b : Block) (n : Need) (m : Memo) :=
  Copied w b n m ∨ Renews w.address b n m ∨ recorded? w n b = some m

abbrev Retains (p : Plan) (w : Worker) (n d : Need) (raw : Block) (label : String) :=
  (∀ key ∈ p.keys, Peeling.Stable w.address (w.address key) raw) ∧
  (∀ m ∈ d.saved, (m ∈ n.saved ∧ (Unwritten w raw m ∨ (restored? n raw).isSome)) ∨ Established w raw n m) ∧
  (∀ x ∈ d.inputs, defines p.offer w raw label x ∨ x ∈ n.inputs ∧ Peeling.Stable w.address (w.address x) raw)

abbrev Plan.keeps (p : Plan) (w : Worker) (pc : String) (raw : Block) :=
  ∀ label ∈ Peeling.edges raw, Retains p w (p.need pc) (p.need label) raw label ∧ p.carries w.address pc raw label

def Plan.current (p : Plan) (pc : String) : Block → Block
  | .transfer f => .transfer (Ordered.restoreTest (p.time pc) f)
  | b => b

abbrev Align (p : Plan) (h c : Worker) (pc : String) (raw dest : Block) :=
  let e := (p.need pc).block dest (p.current pc raw)
  Peeling.moved p.label e = Peeling.moved id dest ∧ (Scoped.frame h c).Contains e ∧ p.keeps h pc raw

def Plan.follows (p : Plan) (hot cold : Worker) (dest : Block) (next : String) :=
  match hot.fetch next with
  | none => False
  | some raw => Align p hot cold next raw dest

instance : Decidable (Plan.follows p h c dest next) := by unfold Plan.follows; split <;> infer_instance

abbrev Follows (p : Plan) (hot cold : Worker) (dest : Block) (f : Fragment) :=
  ∀ next ∈ Peeling.edges (.transfer f), p.follows hot cold dest next

inductive Point (p : Plan) (hot cold : Worker) (pc : String) (dest : Block) : Block → Prop where
  | usual (matched : Align p hot cold pc raw dest) : Point p hot cold pc dest raw
  | setup (safe : Stage p hot.address pc next acts)
      (steps : Follows p hot cold dest (fragment acts next)) :
      Point p hot cold pc dest (.transfer (fragment acts next))

def checkPoint (p : Plan) (w c : Worker) (pc : String) (dest raw : Block) :
    Option (PLift (Point p w c pc dest raw)) := do
  if h : Align p w c pc raw dest then return ⟨.usual h⟩
  match raw with
  | .transfer ⟨[],xs,next⟩ =>
    let batch ← Stage.inspect p w.address pc next xs
    if after_ : Follows p w c dest (fragment xs next) then return ⟨.setup batch.down after_⟩
    none
  | _ => none

end Vive.C.Scalar.Motion
