-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Model
import Vive.C.Views.Worker.Blocks
import Vive.C.Scalar.Scope.References

/-! Find the scalar path following a successful speculative byte.
    The actual labels determine its length. Extra jumps and several
    byte-dependent tests can occur between the load and increment. -/
namespace Vive.C.Views.Lanes
open Scalar (Expr Place)

inductive Phase where
  | enter
  | read
  | receiving
  | loaded
  | advanced
  deriving DecidableEq, Repr

def Phase.sampled : Phase → Bool
  | .enter | .read => false
  | _ => true

abbrev startPhase (p : Plan) : Phase := if p.target.isSome then .receiving else .loaded
abbrev update (p : Plan) (dst : Place) := Expr.binary p.method.op (word dst) (word p.last)

abbrev less (p : Plan) := Expr.binary .lt (word p.range.cursor) p.range.limit.expr
abbrev done (p : Plan) := Expr.binary .eq (word p.range.cursor) p.range.limit.expr
abbrev Window.canAdd (p : Window) (k : UInt64) :=
  Expr.binary .le (word p.cursor) (number (UInt64.size-1-k.toNat).toUInt64)
abbrev Window.advances (w : Window) (e : Expr) :=
  e = .binary .add (word w.cursor) (number 1) ∨ e = .binary .add (number 1) (word w.cursor)
abbrev within (p : Plan) := Expr.binary .lt (word p.range.cursor) (word (.field p.range.source "len"))

abbrev loads (p : Plan) (check : Option Expr) (t : Transfer) :=
  t.view = p.range.source ∧ t.index = word p.range.cursor ∧ t.action = .load p.last ∧ (check = none ∨ check = some (within p))

abbrev bytes := (List.range 256).map Nat.toUInt8

/-- Branches reading only the sampled byte can be checked on its finite domain. -/
abbrev localTest (last : Place) (permit : UInt8 → Prop) (e : Expr) (dir : Bool) :=
  (∀ o ∈ Scalar.Scoped.references e, o = .outer last) ∧
  ∀ x ∈ bytes, permit x → test (sensor last x) e = some dir

/-- A search and a speculative batch justify scalar branches in different ways. -/
abbrev Choice := Phase → Expr → Bool → Prop
abbrev chooses (p : Plan) : Choice := fun k e dir => k.sampled ∧ localTest p.last (fun x => p.trial x = some true) e dir

inductive Action (p : Plan) (select : Choice) : Phase → Block → Phase → String → Prop where
  | jump : Action p select k (.jump next) k next
  | below : Action p select .enter (.branch (less p) y n) .read y
  | equal : Action p select .enter (.branch (done p) y n) .read n
  | sample (shape : loads p check t) : Action p select .read (.byte check t) (startPhase p) t.success
  | take (pass : select k e true) : Action p select k (.branch e y n) k y
  | skip (pass : select k e false) : Action p select k (.branch e y n) k n
  | reduce (target : p.target = some dst) : Action p select .receiving (.assign dst (update p dst) l) .loaded l
  | check : Action p select .loaded (.branch (p.range.canAdd 1) y n) .loaded y
  | step (unit : p.range.advances e) : Action p select .loaded (.assign p.range.cursor e l) .advanced l

private def transition (p : Plan) (select : Choice) [∀ k e dir, Decidable (select k e dir)] (k : Phase) (b : Block) :
    Option {t : Phase × String // Action p select k b t.1 t.2} :=
  match k,b with
  | k,.jump l => some ⟨(k,l),.jump⟩
  | .enter,.branch c y n =>
    if ok : c = less p then some ⟨(.read,y),ok.symm ▸ .below⟩
    else if ok : c = done p then some ⟨(.read,n),ok.symm ▸ .equal⟩ else none
  | .read,.byte check t =>
    if ok : loads p check t then some ⟨(startPhase p,t.success),.sample ok⟩ else none
  | k,.branch e y n =>
    if ok : k = .loaded ∧ e = p.range.canAdd 1 then some ⟨(.loaded,y),ok.1.symm ▸ ok.2.symm ▸ .check⟩ else
    if ok : select k e true then some ⟨(k,y),.take ok⟩ else
    if ok : select k e false then some ⟨(k,n),.skip ok⟩ else none
  | .receiving,.assign dst e l =>
    if ok : p.target = some dst ∧ e = update p dst then some ⟨(.loaded,l),ok.2.symm ▸ .reduce ok.1⟩ else none
  | .loaded,.assign dst value l =>
    if ok : dst = p.range.cursor ∧ p.range.advances value then some ⟨(.advanced,l),ok.1.symm ▸ .step ok.2⟩ else none
  | _,_ => none

inductive Route (w : Worker) (edge : κ → Block → κ → String → Prop) (finish : String × κ) : String → κ → Nat → Prop where
  | done : Route w edge finish finish.1 finish.2 0
  | more (found : w.fetch l = some b) (step : edge k b k' dst) (tail : Route w edge finish dst k' n) :
      Route w edge finish l k (n+1)

def route [DecidableEq κ] (w : Worker) {edge : κ → Block → κ → String → Prop}
    (pick : (k : κ) → (b : Block) → Option {t : κ × String // edge k b t.1 t.2})
    (finish : String × κ) (label : String) (k : κ) (fuel : Nat) : Option {n // Route w edge finish label k n} :=
  if stop : label = finish.1 ∧ k = finish.2 then some ⟨0,stop.1.symm ▸ stop.2.symm ▸ .done⟩ else
  match fuel with
  | 0 => none
  | n+1 => do
    let ⟨b,found⟩ ← (w.fetch label).attach
    let step ← pick k b
    let tail ← route w pick finish step.val.2 step.val.1 n
    return ⟨tail.val+1,.more found step.property tail.property⟩

abbrev Path (w : Worker) (p : Plan) (select : Choice) := Route w (Action p select)

def path (w : Worker) (p : Plan) (select : Choice) [∀ k e dir, Decidable (select k e dir)] :=
  route w (transition p select)

def cycle (w : Worker) (p : Plan) := path w p (chooses p) (p.fallback,.advanced) p.fallback .enter w.blocks.length

def cost (w : Worker) (p : Plan) := ((cycle w p).map Subtype.val).getD 0

end Vive.C.Views.Lanes
