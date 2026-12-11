-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Labels
import Vive.C.Scalar.Peeling.Trip

/-! Infer a candidate mapping from the two copies and entry gate to
    the ordinary loop. The checked rules compare the actual blocks
    and prove the proposed distance at each reached label. -/
namespace Vive.C.Scalar.Peeling

structure Gate where
  trip : Trip
  ordinary : String
  short : String
  done : String

def Gate.body (g : Gate) := g.trip.gate g.ordinary g.short g.done

def Gate.read? : Block → Option Gate
  | .transfer ⟨_,[.branch (.unary .logicalNot (.binary .lt (.load (.outer i)) (.load (.outer n)))) d,
      .branch _ ordinary],s⟩ => some ⟨⟨i,n⟩,ordinary,s,d⟩
  | _ => none

structure Test where
  trip : Trip
  yes : String
  no : String

def Test.read? : Block → Option Test
  | .transfer ⟨_,[.branch (.binary .lt (.load (.outer i)) (.load (.outer n))) yes],no⟩ =>
    some ⟨⟨i,n⟩,yes,no⟩
  | _ => none

def moved (f : String → String) (b : Block) := (Control.Layout.mapped f).block b

structure Plan where
  label : String → String
  need : String → Option Band

private def phase (name : String) : Option (String × Bool) := do
  let [_,suffix] := name.splitOn "_short_" | none
  let [head,copy] := suffix.splitOn "_" | none
  return ("L" ++ head ++ "_entry",copy == "1")

private def steps (w : Worker) : List (String × Band) := Id.run do
  let mut states := []
  let mut marks := []
  for (label,b) in w.blocks do
    let some stage := phase label | continue
    let usual := (w.fetch stage.1).bind Gate.read?
    let some g := usual | continue
    let init := if stage.2 then Band.second g.trip else Band.first g.trip
    let d := (states.lookup stage).getD init
    marks := (label,d) :: marks
    if let .transfer f := b then
      if f == d.counter.bump f.next then states := (stage,d.next) :: states
  return marks

def originalLabel (label : String) := (label.splitOn "_").head!

def names (w : Worker) (pc : String) :=
  if (w.fetch pc).isSome then originalLabel pc else ""

def propose (w : Worker) : Plan :=
  let claims := steps w
  ⟨names w, fun pc => claims.lookup pc⟩

namespace Plan
variable (p : Plan)

abbrev Keeps (a : Address) (pc : String) (src : Block) :=
  ∀ dst ∈ edges src, ∀ b ∈ (p.need dst).toList, p.need pc = some b ∧ b.counter.Stays a src

abbrev Same (a : Address) (pc : String) (src dst : Block) :=
  moved p.label src = moved id dst ∧ p.Keeps a pc src

abbrev Bumped (a : Address) (pc next : String) (src dst : Block) (b : Band) :=
  p.need pc = some b ∧ 1 ≤ b.low ∧ a b.counter.index ≠ a b.counter.limit ∧
    src = .transfer (b.counter.bump next) ∧ dst = .transfer (b.counter.bump (p.label next)) ∧
    p.need next = some b.next

abbrev Enter (w : Worker) (src dst : Block) (g : Gate) :=
  g.trip.Valid w ∧ src = .transfer g.body ∧ dst = .transfer (g.trip.check (p.label g.ordinary) (p.label g.done)) ∧
    p.label g.short = p.label g.ordinary ∧ p.need g.ordinary = none ∧ p.need g.done = none ∧
    p.need g.short = some (Band.first g.trip)

abbrev Again (cold : Worker) (pc head : String) (src dst : Block) (t : Test) :=
  p.need pc = some (Band.first t.trip).next ∧ src = .transfer (t.trip.check t.yes t.no) ∧ dst = .transfer (goto_ head) ∧
    cold.fetch head = some (.transfer (t.trip.check (p.label t.yes) (p.label t.no))) ∧
    p.need t.yes = some (Band.second t.trip) ∧ p.need t.no = none

abbrev Done (cold : Worker) (pc head next : String) (src dst : Block) (t : Test) :=
  p.need pc = some (Band.second t.trip).next ∧ src = .transfer (goto_ next) ∧ dst = .transfer (goto_ head) ∧
    cold.fetch head = some (.transfer (t.trip.check t.yes (p.label next))) ∧ p.need next = none

instance : Decidable (p.Keeps a pc src) := by unfold Keeps; infer_instance

end Plan

inductive Rule (hot cold : Worker) (p : Plan) (pc : String) (src dst : Block) : Prop where
  | same (h : p.Same hot.address pc src dst)
  | bump (h : p.Bumped hot.address pc next src dst b)
  | enter (h : p.Enter hot src dst g)
  | again (h : p.Again cold pc head src dst t)
  | done (h : p.Done cold pc head next src dst t)

private def tail? : Block → Option String
  | .transfer f => some f.next
  | _ => none

def checkRule (hot cold : Worker) (p : Plan) (pc : String) (src dst : Block) :
    Option (PLift (Rule hot cold p pc src dst)) := do
  if h : p.Same hot.address pc src dst then return ⟨.same h⟩
  let f ← tail? src
  let r ← tail? dst
  if let some b := p.need pc then
    if h : p.Bumped hot.address pc f src dst b then return ⟨.bump h⟩
  if let some g := Gate.read? src then
    if h : p.Enter hot src dst g then return ⟨.enter h⟩
  if let some t := Test.read? src then
    if h : p.Again cold pc r src dst t then return ⟨.again h⟩
  let t ← (cold.fetch r).bind Test.read?
  if h : p.Done cold pc r f src dst t then return ⟨.done h⟩ else none

end Vive.C.Scalar.Peeling
