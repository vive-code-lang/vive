-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Program

/-! Recover the ordinary cycle from its parsed labels. Descending
    loops decrement before the two transfers. Ascending loops
    increment after them. Each transfer keeps its own refusal edge. -/
namespace Vive.C.Views.Relocate

open Scalar (Place Expr)
open Counted (constant operand)

inductive Phase where
  | test | fetch | put | advanceSrc | advanceDst | decrement | latch
  deriving Repr, DecidableEq

def phases := [Phase.test,.fetch,.put,.advanceSrc,.advanceDst,.decrement,.latch]

structure Route where
  advanceSrc : String
  advanceDst : String
  fetch : String
  put : String
  decrement : String
  latch : String
  exit : String
  sample : Place
  widened : Bool
  loadFail : Option String
  storeFail : Option String
  countdown : Countdown
  deriving Repr, DecidableEq

def Route.label (r : Route) (p : Plan) : Phase → String
  | .test => p.fallback
  | .fetch => r.fetch
  | .put => r.put
  | .advanceSrc => r.advanceSrc
  | .advanceDst => r.advanceDst
  | .decrement => r.decrement
  | .latch => r.latch

def firstPhase (down : Bool) : Phase := if down then .advanceSrc else .fetch
def afterPut (down : Bool) : Phase := if down then .decrement else .advanceSrc
def afterAdvance (down : Bool) : Phase := if down then .fetch else .decrement

def inc (neg : Bool) (p : Place) := Expr.binary (if neg then .sub else .add) (operand p) (constant 1)
def guard_ (view index : Place) := Expr.binary .lt (operand index) (operand (.field view "len"))
def accessRow (v i : Place) (action : Transfer.Action) (ok : String) (fail : Option String) : Block :=
  let cond_ := if fail.isSome then some (guard_ v i) else none
  let bounds := if fail.isSome then Transfer.Bounds.checked else .omitted
  .byte cond_ ⟨⟨v,operand i,action⟩,⟨bounds,false⟩,ok,fail⟩

def Route.value (r : Route) := if r.widened then Expr.cast .u64 (operand r.sample) else operand r.sample

def Route.block (r : Route) (t : Plan) : Phase → Block
  | .test => (r.countdown.branch t.laps r.exit t.body).block
  | .fetch => accessRow t.view t.read (.load r.sample) r.put r.loadFail
  | .put => accessRow t.view t.write (.store r.value) (r.label t (afterPut t.down)) r.storeFail
  | .advanceSrc => .assign t.read (inc t.down t.read) r.advanceDst
  | .advanceDst => .assign t.write (inc t.down t.write) (r.label t (afterAdvance t.down))
  | .decrement => .assign t.laps (inc true t.laps) r.latch
  | .latch => .jump t.fallback

private def nextLabel (w : Worker) (loc : String) := do
  match ← w.fetch loc with
  | .assign _ _ next => some next
  | .byte _ b => some b.success
  | _ => none

def route? (w : Worker) (p : Plan) : Option Route := do
  let .branch test_ yes no ← w.fetch p.fallback | none
  let countdown ← Countdown.read? p.laps test_
  let (exit,l1) := countdown.order yes no
  let l2 ← nextLabel w l1
  let l3 ← nextLabel w l2
  let l4 ← nextLabel w l3
  let l5 ← nextLabel w l4
  let l6 ← nextLabel w l5
  let (a,b,x,y) := if p.down then (l1,l2,l3,l4) else (l3,l4,l1,l2)
  let .byte _ get ← w.fetch x | none
  let .load sample := get.action | none
  let .byte _ set ← w.fetch y | none
  let widened := set.action matches .store (.cast .u64 _)
  return ⟨a,b,x,y,l5,l6,exit,sample,widened,get.failure,set.failure,countdown⟩

inductive Port where
  | read | write | laps | sample
  deriving Repr, DecidableEq

def ports := [Port.read,.write,.laps,.sample]

def Route.place (r : Route) (p : Plan) : Port → Place
  | .read => p.read
  | .write => p.write
  | .laps => p.laps
  | .sample => r.sample

def owner (index : Port → Nat) (i : Nat) := ports.find? (fun u => index u == i)

def Plan.reserved (p : Plan) := ["laps","bytes",if p.terminal?.isSome then "tail" else "skip"]

structure Check (w : Worker) (p : Plan) where
  route : Route
  complete : p.terminal? = none ∨ p.terminal? = some (route.sample,route.exit)
  view : Nat
  index : Port → Nat
  first : p.body = route.label p (firstPhase p.down)
  row : ∀ ph, w.fetch (route.label p ph) = some (route.block p ph)
  descriptor : view? w.vars p.view = some view
  mutable : view? w.vars p.view true = some view
  separate : owner index view = none
  number : ∀ u, number? w.vars (route.place p u) = some (index u)
  full : ∀ u, word32 w.vars (index u) → u = .sample ∧ route.widened
  unique : ∀ u, owner index (index u) = some u
  fresh : w.vars.all fun v => !p.reserved.contains v.name

theorem Check.word (c : Check w p) (u : Port) (ok : u ≠ .sample := by decide) :
    word? w.vars (c.route.place p u) = some (c.index u) := by
  have wide : word32 w.vars (c.index u) = false := Bool.eq_false_iff.mpr fun on => ok (c.full u on).1
  simp [word?,c.number u,wide]

private theorem allPorts (u : Port) : u ∈ ports := by cases u <;> simp [ports]
private theorem allPhases (ph : Phase) : ph ∈ phases := by cases ph <;> simp [phases]

def inspect (w : Worker) (p : Plan) : Option (Check w p) := do
  let r ← route? w p
  let i ← view? w.vars p.view true
  let idx := fun u => (number? w.vars (r.place p u)).getD 0
  if path : p.body = r.label p (firstPhase p.down) ∧ ∀ ph ∈ phases, w.fetch (r.label p ph) = some (r.block p ph) then
    if view : view? w.vars p.view = some i ∧ view? w.vars p.view true = some i ∧ owner idx i = none then
      if words : ∀ u ∈ ports, number? w.vars (r.place p u) = some (idx u) ∧ (word32 w.vars (idx u) → u = .sample ∧ r.widened) ∧ owner idx (idx u) = some u then
        if valid : (p.terminal? = none ∨ p.terminal? = some (r.sample,r.exit)) ∧
            (w.vars.all fun v => !p.reserved.contains v.name) then
          return ⟨r,valid.1,i,idx,path.1,fun ph => path.2 ph (allPhases ph),view.1,view.2.1,view.2.2,
            fun u => (words u (allPorts u)).1,fun u => (words u (allPorts u)).2.1,fun u => (words u (allPorts u)).2.2,valid.2⟩
  none

end Vive.C.Views.Relocate
