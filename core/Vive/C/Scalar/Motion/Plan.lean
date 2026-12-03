-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Batch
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

def Need.expand (n : Need) (e : Expr) : Expr :=
  match e with
  | .load (.outer key) =>
    match n.saved.find? (·.key == key) with
    | some m => m.expr
    | none => e
  | _ => e

def Need.body (n : Need) : Fragment → Fragment
  | ⟨[],[.assign d e],l⟩ => ⟨[],[.assign d (n.expand e)],l⟩
  | f => f

def Need.block (n : Need) : Block → Block
  | .transfer f => .transfer (n.body f)
  | other => other

abbrev Plan.keeps (p : Plan) (a : Address) (pc : String) (raw : Block) :=
  ∀ label ∈ Peeling.edges raw, (p.need pc).covers (p.need label) ∧
    ∀ dep ∈ p.keys ++ (p.need label).cells, Peeling.Stable a (a dep) raw

abbrev Align (p : Plan) (v : Scoped.View) (pc : String) (raw dest : Block) :=
  let e := (p.need pc).block raw
  Peeling.moved p.label e = Peeling.moved id dest ∧ v.Contains e ∧ p.keeps v.inner pc raw

inductive Point (p : Plan) (view : Scoped.View) (hot : Worker) (pc : String) (dest : Block) : Block → Prop where
  | usual (matched : Align p view pc raw dest) : Point p view hot pc dest raw
  | setup (safe : Batch p.keys view.inner (p.need next) (p.need pc) acts)
      (hit : hot.fetch next = some following) (matched : Align p view next following dest) :
      Point p view hot pc dest (.transfer ⟨[],acts,next⟩)

def checkPoint (p : Plan) (v : Scoped.View) (w : Worker) (pc : String) (dest raw : Block) :
    Option (PLift (Point p v w pc dest raw)) := do
  if h : Align p v pc raw dest then return ⟨.usual h⟩
  match raw with
  | .transfer ⟨[],xs,next⟩ =>
    let batch ← Batch.check p.keys v.inner (p.need next) (p.need pc) xs
    match hit : w.fetch next with
    | some b =>
      if ok : Align p v next b dest then return ⟨.setup batch.down hit ok⟩
      none
    | none => none
  | _ => none

end Vive.C.Scalar.Motion
