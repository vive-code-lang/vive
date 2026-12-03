-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Batch
import Vive.C.Scalar.Motion.Alternates
import Vive.C.Scalar.Peeling.Plan
import Vive.C.Scalar.Scope.Frames

/-! The ordinary control point for a motion block and the facts
    needed there. The validator checks each proposed transition
    against the actual pair of parsed statements. -/
namespace Vive.C.Scalar.Motion

structure Plan where
  keys : List Place
  need : String → Need
  label : String → String

abbrev Plan.layout (p : Plan) := Control.Layout.mapped p.label

def Need.expand (n : Need) (want : Option Expr) (e : Expr) : Expr :=
  match e with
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

abbrev Established (w : Worker) (b : Block) (n : Need) (m : Memo) := Copied w b n m ∨ Renews w.address b n m

abbrev Retains (p : Plan) (w : Worker) (n d : Need) (raw : Block) (label : String) :=
  (∀ key ∈ p.keys, Peeling.Stable w.address (w.address key) raw) ∧
  (∀ m ∈ d.saved, (m ∈ n.saved ∧ ∀ x ∈ m.cells, Peeling.Stable w.address (w.address x) raw) ∨ Established w raw n m) ∧
  (∀ x ∈ d.inputs, produces w raw label x ∨ x ∈ n.inputs ∧ Peeling.Stable w.address (w.address x) raw)

abbrev Plan.keeps (p : Plan) (w : Worker) (pc : String) (raw : Block) :=
  ∀ label ∈ Peeling.edges raw, Retains p w (p.need pc) (p.need label) raw label

abbrev Align (p : Plan) (h c : Worker) (pc : String) (raw dest : Block) :=
  let e := (p.need pc).block dest raw
  Peeling.moved p.label e = Peeling.moved id dest ∧ (Scoped.frame h c).Contains e ∧ p.keeps h pc raw

inductive Point (p : Plan) (hot cold : Worker) (pc : String) (dest : Block) : Block → Prop where
  | usual (matched : Align p hot cold pc raw dest) : Point p hot cold pc dest raw
  | setup (safe : Batch p.keys hot.address (p.need next) (p.need pc) acts)
      (hit : hot.fetch next = some following) (matched : Align p hot cold next following dest) :
      Point p hot cold pc dest (.transfer ⟨[],acts,next⟩)

def checkPoint (p : Plan) (w c : Worker) (pc : String) (dest raw : Block) :
    Option (PLift (Point p w c pc dest raw)) := do
  if h : Align p w c pc raw dest then return ⟨.usual h⟩
  match raw with
  | .transfer ⟨[],xs,next⟩ =>
    let batch ← Batch.check p.keys w.address (p.need next) (p.need pc) xs
    match hit : w.fetch next with
    | some b =>
      if ok : Align p w c next b dest then return ⟨.setup batch.down hit ok⟩
      none
    | none => none
  | _ => none

end Vive.C.Scalar.Motion
