-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Frontend
import ViveProofs.Optimization.Selected
import Vive.Compiler.Optimization.Lowering
import Vive.Compiler.Rendered.Export

/-!
# Dispatch from the authored interpretation through compiler preparation

Source selection retains the original declarations, the name map and
the interpreted worker table. Follow the engines independently in that
table, the linked graph and the optimizer output. The public types
and initial occupancy at the interpreted entry supply the input
premise of both comparisons.
-/
namespace ViveProofs.Optimization
open Vive.Core Reference
open Vive.Compiler.Optimization Selected
open Vive.Compiler.Correspondence.Link (SameFrame)
open FrameOccupancy.Composition (Inputs)

variable {source : Surface.Selected input src catalog root}

structure Pipeline (source : Surface.Selected input src catalog root) (target : Checked) where
  link : Comparison source.whole.meaning source.graph root
  optimize : Comparison source.graph target root
  records : source.whole.meaning.records = source.graph.records
  entry : SameFrame link.before.decl link.after.decl

namespace Pipeline

private def authored (source : Surface.Selected input src catalog root) : Result (Comparison source.whole.meaning source.graph root) := do
  let w := source.whole
  if ordinary : (w.meaning.findProc? root).any (·.decl.nativeLeaf.isNone) then
    let exact_ : Exact w.meaning source.graph root := ⟨ordinary,w.forward,w.backward⟩
    return ← Selected.compare w.meaning source.graph root (.ok ⟨.frame,.exact exact_⟩)
  throw s!"{root}: missing interpreted worker body"

def read (source : Surface.Selected input src catalog root) (target : Checked) (picks : List Worker) :
    Result (Pipeline source target) := do
  let link ← authored source
  if ok : source.whole.meaning.records = source.graph.records ∧ SameFrame link.before.decl link.after.decl then
    let original := inspectGraph source.graph target root (picks := picks)
    return ⟨link,← Selected.compare source.graph target root original picks,ok.1,ok.2⟩
  throw s!"{root}: the source interpretation changed the linked frame"

variable (path : Pipeline source target) {args : Slots}

theorem connected : path.link.after = path.optimize.before :=
  Option.some.inj (path.link.target.symm.trans path.optimize.source)

theorem linked_input (typed : Inputs source.whole.meaning.records path.link.before.decl args) :
    Inputs source.graph.records path.optimize.before.decl args := by
  rw [←path.records,←path.connected]
  exact input_frame path.entry typed

def arbitrary := path.link.arbitrary && path.optimize.arbitrary

theorem runWith (options : path.arbitrary = true ∨ cfg = {}) (typed : Inputs source.whole.meaning.records path.link.before.decl args) :
    Runs source.whole.meaning path.link.before args cfg policy mem out ↔ Runs target path.optimize.after args cfg policy mem out := by
  have left := options.imp_left (fun h => (Bool.and_eq_true_iff.mp h).1)
  have right := options.imp_left (fun h => (Bool.and_eq_true_iff.mp h).2)
  rw [path.link.runWith left typed,path.connected]
  exact path.optimize.runWith right (path.linked_input typed)

theorem callable (a : gate source.whole.meaning = .ok ()) (b : gate target = .ok ())
    (typed : Inputs source.whole.meaning.records path.link.before.decl args) :
    Calls source.whole.meaning path.link.before args policy mem out ↔ Calls target path.optimize.after args policy mem out := by
  rw [Selected.allowed a,Selected.allowed b]
  exact path.runWith (.inr rfl) typed

/-- Retain the successful production result with its graph comparison. -/
structure Product (source : Surface.Selected input src catalog root) (actual : Result α) (graph : α → Checked) where
  issued : α
  result : actual = .ok issued
  path : Pipeline source (graph issued)

def product (source : Surface.Selected input src catalog root) (actual : Result α) (graph : α → Checked) (workers : α → List Worker) :
    Result (Product source actual graph) := do
  match actual with
  | .ok result => return ⟨result,rfl,← read source (graph result) (workers result)⟩
  | .error why => throw why

/-- Select the graph emitted by the optimizer before choosing native storage. -/
def optimized (source : Surface.Selected input src catalog root) :=
  product source (beforeLayout source.graph root) (·.graph) selectedChoices

/-- The native worker preparation used by the default coverage query. -/
def lowered (source : Surface.Selected input src catalog root) :=
  product source (Native.Lowering.prepare source.graph root "" false (admittedByteLoans := true)) (·.graph) choices

/-- Select the worker graph from the callable prepared with the caller's
symbol, runtime policy, host-view ABI, and optimizer configuration. -/
def prepared (source : Surface.Selected input src catalog root) (req : Vive.Compiler.Rendered.Request) :=
  product source (req.prepare source.graph root) (·.lowering.graph) (fun v => choices v.lowering)

theorem Product.corresponds (c : Product source actual getGraph) (done : actual = .ok value)
    (options : c.path.arbitrary = true ∨ cfg = {}) (typed : Inputs source.whole.meaning.records c.path.link.before.decl args) :
    (getGraph value).findProc? root = some c.path.optimize.after ∧
    (Runs source.whole.meaning c.path.link.before args cfg policy mem out ↔ Runs (getGraph value) c.path.optimize.after args cfg policy mem out) := by
  cases Except.ok.inj (c.result.symm.trans done)
  exact ⟨c.path.optimize.target,c.path.runWith options typed⟩

end Pipeline
end ViveProofs.Optimization
