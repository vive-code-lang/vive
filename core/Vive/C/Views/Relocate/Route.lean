-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Program
import Vive.Analysis.Premises

/-! Recover the ordinary cycle from its parsed labels. Descending
    loops decrement before the two transfers. Ascending loops
    increment after them. Each transfer keeps its own refusal edge. -/
namespace Vive.C.Views.Relocate

open Scalar (Place Expr)
open Counted (constant operand)

inductive Phase where
  | test | fetch | put | advanceFirst | advanceSecond | decrement | latch
  deriving Repr, DecidableEq

def phases := [Phase.test,.fetch,.put,.advanceFirst,.advanceSecond,.decrement,.latch]

inductive Update where
  | add | addLeft | sub

def Update.expr (style : Update) (down : Bool) (p : Place) : Expr :=
  let amount := if down then -1 else (1 : UInt64)
  match style with
  | .add => .binary .add (operand p) (constant amount)
  | .addLeft => .binary .add (constant amount) (operand p)
  | .sub => .binary .sub (operand p) (constant (-amount))

structure Route where
  advanceFirst : String
  advanceSecond : String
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
  writeFirst : Bool
  (firstOp secondOp countOp : Update)

def Route.label (r : Route) (p : Plan) : Phase → String
  | .test => p.fallback
  | .fetch => r.fetch
  | .put => r.put
  | .advanceFirst => r.advanceFirst
  | .advanceSecond => r.advanceSecond
  | .decrement => r.decrement
  | .latch => r.latch

def firstPhase (down : Bool) : Phase := if down then .advanceFirst else .fetch
def afterPut (down : Bool) : Phase := if down then .decrement else .advanceFirst
def afterAdvance (down : Bool) : Phase := if down then .fetch else .decrement

def advance (t : Plan) (writer : Bool) (u : Update) (next : String) : Block :=
  let x := if writer then t.write else t.read
  .assign x (u.expr t.down x) next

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
  | .advanceFirst => advance t r.writeFirst r.firstOp r.advanceSecond
  | .advanceSecond => advance t (!r.writeFirst) r.secondOp (r.label t (afterAdvance t.down))
  | .decrement => .assign t.laps (r.countOp.expr true t.laps) r.latch
  | .latch => .jump t.fallback

def Route.row (r : Route) (w : Worker) (p : Plan) (ph : Phase) :=
  let loc := r.label p ph
  match ph with
  | .test | .latch => (w.fetch loc,1)
  | _ => actionAt w loc

private def update? (w : Worker) (loc : String) : Option (Place × String × Update) := do
  let .assign p e next ← (actionAt w loc).1 | none
  return (p,next,match e with
    | .binary .sub .. => .sub
    | .binary .add (.literal ..) _ => .addLeft
    | _ => .add)

private def fromPairs (w : Worker) (p : Plan) (d : Countdown) (exit bump fetch : String) : Option Route := do
  let .byte _ r ← (actionAt w fetch).1 | none
  let .load sample := r.action | none
  let .byte _ s ← (actionAt w r.success).1 | none
  let widened := s.action matches .store (.cast .u64 _)
  let (dst,next,first) ← update? w bump
  let (_,after_,second) ← update? w next
  let dec := if p.down then s.success else after_
  let (_,latch,count) ← update? w dec
  return ⟨bump,next,fetch,r.success,dec,latch,exit,sample,widened,r.failure,s.failure,d,
    dst == p.write,first,second,count⟩

def route? (w : Worker) (p : Plan) : Option Route := do
  let .branch test_ yes no ← w.fetch p.fallback | none
  let countdown ← Countdown.read? p.laps test_
  let (exit,first) := countdown.order yes no
  let next := fun loc => successor (actionAt w loc).1
  let second ← next (← next first)
  let (bump,fetch) := if p.down then (first,second) else (second,first)
  fromPairs w p countdown exit bump fetch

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
  view : Nat
  index : Port → Nat
  first : p.body = route.label p (firstPhase p.down)
  row : ∀ ph, (route.row w p ph).1 = some (route.block p ph)
  descriptor : view? w.vars p.view = some view
  mutable : view? w.vars p.view true = some view
  separate : owner index view = none
  number : ∀ u, number? w.vars (route.place p u) = some (index u)
  full : ∀ u, word32 w.vars (index u) → u = .sample ∧ route.widened
  unique : ∀ u, owner index (index u) = some u
  complete : p.terminal? = none ∨ p.terminal? = some (route.sample,route.exit)
  fresh : w.vars.all fun v => !p.reserved.contains v.name

theorem Check.word (c : Check w p) (u : Port) (ok : u ≠ .sample := by decide) :
    word? w.vars (c.route.place p u) = some (c.index u) := by
  have wide : word32 w.vars (c.index u) = false := Bool.eq_false_iff.mpr fun on => ok (c.full u on).1
  simp [word?,c.number u,wide]

private def every [DecidableEq α] (xs : List α) (all : ∀ a, a ∈ xs)
    (f : α → Prop) [DecidablePred f] : Decidable (∀ a, f a) :=
  decidable_of_iff (∀ a ∈ xs, f a) ⟨fun h a => h a (all a),fun h a _ => h a⟩

local instance (f : Port → Prop) [DecidablePred f] : Decidable (∀ a, f a) :=
  every ports (by intro a; cases a <;> simp [ports]) f

local instance (f : Phase → Prop) [DecidablePred f] : Decidable (∀ a, f a) :=
  every phases (by intro a; cases a <;> simp [phases]) f

def inspect (w : Worker) (p : Plan) : Option (Check w p) := do
  let r ← route? w p
  let i ← view? w.vars p.view true
  let idx := fun u => (number? w.vars (r.place p u)).getD 0
  Analysis.Premises.construct? (Check.mk (w:=w) (p:=p) r i idx)

end Vive.C.Views.Relocate
