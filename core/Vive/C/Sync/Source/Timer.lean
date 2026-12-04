-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Plan

/-! A source actor’s timer counts the checked instructions remaining before its next interaction or return. The stock scheduler uses parity when both actors are active and chooses the live actor after its sibling returns. A turn decrements one timer or receives one provider result and installs the next segment. -/
namespace Vive.C.Sync.Source

open Core.Reference.Interleaving
open Joined (Side Phase Config)
open Native (Recipe)
variable {p : Core.Checked}

def priority (i : Nat) := if i % 2 == 0 then Side.left else .right
def index : Side → Nat | .left => 0 | .right => 1
@[simp] theorem choice_eq (s : Side) : priority (index s) = s := by cases s <;> rfl

structure Timer (p : Core.Checked) (Stage : Type := Phase) where
  node : Node p Stage
  wait_ : Side → Nat

namespace Timer
variable (t : Timer p Stage)
abbrev phase := t.node.phase
abbrev top := t.node.team.at
def stopped (s : Side) := t.wait_ s == 0 && (t.top s).stopped
def done := t.stopped .left && t.stopped .right
def choose (wanted : Side) := if t.stopped .left then Side.right else if t.stopped .right then .left else wanted
def set (s : Side) (k : Nat) : Timer p Stage := {t with wait_ := fun side => if side = s then k else t.wait_ side}
def post (s : Side) (phase : Stage) (head : Head p) (k : Nat) : Timer p Stage :=
  {t.set s k with node := ⟨phase,t.node.team.put s head⟩}

theorem chose (ok : t.stopped s = false) : t.choose s = s := by
  cases s <;> simp [choose,ok]

theorem chooses (more : t.done = false) (s : Side) : t.stopped (t.choose s) = false := by
  cases l : t.stopped .left <;> cases r : t.stopped .right <;> cases s <;> simp_all [choose,done]

theorem selecting (t : Timer p Stage) (ok : t.stopped s = false) : t.done = false := by cases s <;> simp [done,ok]

@[simp] theorem setting : (t.set s k).wait_ s = k := by simp [set]
@[simp] theorem posting : (t.post s stage head k).wait_ s = k := by simp [post]
theorem other (ne : r ≠ s) : (t.set s k).wait_ r = t.wait_ r := by simp [set,ne]
end Timer

theorem Timer.again (v : Timer p Stage) : (v.set s n).set s k = v.set s k := by
  unfold Timer.set
  congr 1
  funext side
  split <;> simp_all

theorem Timer.self (v : Timer p Stage) : v.set s (v.wait_ s) = v := by
  cases v
  unfold Timer.set
  congr 1
  funext side
  split <;> simp_all

abbrev Closed (cfg : Config) (seed : UInt64) (last : Last) (nodes : List (Node p)) :=
  Joined.Network.Closed (finished last) (edge cfg seed) nodes

structure Rules (β : Type) (p : Core.Checked) (Stage : Type) where
  sample : β → Input
  reader : Core.Reference.Library.Adapter.Reader (env ∘ sample) p
  predict : Stage → Side → Option (Recipe × Stage)

def Rules.advance (rules : Rules β p Stage) (at_ : Head p) (r : Recipe) :=
  Segments.post rules.reader at_ (demand r)

variable {β Stage : Type} {rules : Rules β p Stage}

inductive Move (rules : Rules β p Stage) (t : Timer p Stage) (side : Side) : Timer p Stage → List Recipe → Prop
  | local_ (left : t.wait_ side = k+1) : Move rules t side (t.set side k) []
  | event (ready : t.wait_ side = 0) (expected : rules.predict t.phase side = some (r,phase))
      (issued : rules.advance (t.top side) r = some at_) :
      Move rules t side (t.post side phase at_.next.head at_.next.length) [r]

inductive Play (rules : Rules β p Stage) : Timer p Stage → List Nat → List Recipe → Timer p Stage → Prop
  | nil : Play rules t [] [] t
  | next (step_ : Move rules t (t.choose (priority tick)) u ops) (rest : Play rules u ticks rs v) :
      Play rules t (tick::ticks) (ops++rs) v

theorem Play.append (a : Play rules t xs ops u) (b : Play rules u ys more v) :
    Play rules t (xs++ys) (ops++more) v := by
  induction a with
  | nil => exact b
  | next one _ ih => simpa [List.append_assoc] using Play.next one (ih b)

theorem Move.active (act : Move rules t side u rs) : t.stopped side = false := by
  cases act with
  | local_ count => simp [Timer.stopped,count]
  | @event r phase z count _ _ => rw [Timer.stopped,z.open_]; simp [Segments.Head.stopped]

theorem Move.direct (one : Move rules t side u rs) : Play rules t [index side] rs u := by
  have chosen : t.choose (priority (index side)) = side := by rw [choice_eq,t.chose one.active]
  have step_ : Move rules t (t.choose (priority (index side))) u rs := by rw [chosen]; exact one
  simpa using Play.next step_ .nil

theorem Play.flush (t : Timer p Stage) (s : Side) : Play rules t (List.replicate (t.wait_ s) (index s)) [] (t.set s 0) := by
  generalize h : t.wait_ s = n
  induction n generalizing t with
  | zero => rw [←h,Timer.self,h]; exact .nil
  | succ k ih =>
    have one := (Move.local_ (rules := rules) h).direct
    have rest := ih (t.set s k) (by simp)
    simpa [Timer.again,List.replicate_succ] using one.append rest

def rulesFor (p : Core.Checked) (cfg : Config) (seed : UInt64) : Rules Input p Phase :=
  ⟨id,reader p,Recipe.forecast cfg seed⟩

abbrev Action (cfg : Config) (seed : UInt64) := Move (rulesFor p cfg seed)
abbrev Tour (cfg : Config) (seed : UInt64) := Play (rulesFor p cfg seed)

def start {c : Cursor p} (f : Fork c) : Timer p :=
  ⟨⟨.entry,pair f⟩,fun s => match s with | .left => (pathLeft f).length | .right => (pathRight f).length⟩

end Vive.C.Sync.Source
