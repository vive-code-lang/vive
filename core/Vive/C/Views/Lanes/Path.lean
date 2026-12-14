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

def ordinary (p : Plan) (b : UInt8) : Scalar.Lookup := fun o =>
  if o == .outer p.last then some (integerCell b.toUInt64) else none

abbrev bytes := (List.range 256).map Nat.toUInt8

/-- All source predicates in a committed batch take their successful
    path. Check the implication on the finite byte domain. -/
abbrev takes (p : Plan) (e : Expr) (polarity : Bool) :=
  (∀ o ∈ Scalar.Scoped.references e, o = .outer p.last) ∧
  ∀ x ∈ bytes, p.trial x = some true → test (ordinary p x) e = some polarity

inductive Action (p : Plan) : Phase → Block → Phase → String → Prop where
  | jump : Action p k (.jump next) k next
  | below : Action p .enter (.branch (less p) y n) .read y
  | equal : Action p .enter (.branch (done p) y n) .read n
  | sample (shape : loads p check t) : Action p .read (.byte check t) (startPhase p) t.success
  | take (here : k.sampled) (pass : takes p e true) : Action p k (.branch e y n) k y
  | skip (here : k.sampled) (pass : takes p e false) : Action p k (.branch e y n) k n
  | reduce (target : p.target = some dst) : Action p .receiving (.assign dst (update p dst) l) .loaded l
  | check : Action p .loaded (.branch (p.range.canAdd 1) y n) .loaded y
  | step (unit : p.range.advances e) : Action p .loaded (.assign p.range.cursor e l) .advanced l

private def transition (p : Plan) (k : Phase) (b : Block) :
    Option {t : Phase × String // Action p k b t.1 t.2} :=
  match k,b with
  | k,.jump l => some ⟨(k,l),.jump⟩
  | .enter,.branch c y n =>
    if ok : c = less p then some ⟨(.read,y),ok.symm ▸ .below⟩
    else if ok : c = done p then some ⟨(.read,n),ok.symm ▸ .equal⟩ else none
  | .read,.byte check t =>
    if ok : loads p check t then some ⟨(startPhase p,t.success),.sample ok⟩ else none
  | k,.branch e y n =>
    if ok : k = .loaded ∧ e = p.range.canAdd 1 then some ⟨(.loaded,y),ok.1.symm ▸ ok.2.symm ▸ .check⟩ else
    if valid : k.sampled then
      if ok : takes p e true then some ⟨(k,y),.take valid ok⟩ else
      if ok : takes p e false then some ⟨(k,n),.skip valid ok⟩ else none
    else none
  | .receiving,.assign dst e l =>
    if ok : p.target = some dst ∧ e = update p dst then some ⟨(.loaded,l),ok.2.symm ▸ .reduce ok.1⟩ else none
  | .loaded,.assign dst value l =>
    if ok : dst = p.range.cursor ∧ p.range.advances value then some ⟨(.advanced,l),ok.1.symm ▸ .step ok.2⟩ else none
  | _,_ => none

inductive Path (w : Worker) (p : Plan) : String → Phase → Nat → Prop where
  | done : Path w p p.fallback .advanced 0
  | more (found : w.fetch l = some b) (step : Action p k b k' next) (tail : Path w p next k' n) : Path w p l k (n+1)

def path (w : Worker) (p : Plan) (label : String) (k : Phase) (fuel : Nat) : Option {n // Path w p label k n} :=
  if stop : label = p.fallback ∧ k = .advanced then some ⟨0,stop.1.symm ▸ stop.2.symm ▸ .done⟩ else
  match fuel with
  | 0 => none
  | n+1 => do
    let ⟨b,found⟩ ← (w.fetch label).attach
    let step ← transition p k b
    let tail ← path w p step.val.2 step.val.1 n
    return ⟨tail.val+1,.more found step.property tail.property⟩

def cycle (w : Worker) (p : Plan) := path w p p.fallback .enter w.blocks.length

def cost (w : Worker) (p : Plan) := ((cycle w p).map Subtype.val).getD 0

end Vive.C.Views.Lanes
