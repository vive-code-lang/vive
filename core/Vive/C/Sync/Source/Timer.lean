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

structure Timer (p : Core.Checked) where
  node : Node p
  wait_ : Side → Nat

namespace Timer
variable (t : Timer p)
abbrev phase := t.node.phase
abbrev top := t.node.team.at
def stopped (s : Side) := t.wait_ s == 0 && (t.top s).stopped
def done := t.stopped .left && t.stopped .right
def choose (wanted : Side) := if t.stopped .left then Side.right else if t.stopped .right then .left else wanted
def set (s : Side) (k : Nat) : Timer p := {t with wait_ := fun side => if side = s then k else t.wait_ side}
def post (s : Side) (phase : Phase) (head : Head p) (k : Nat) : Timer p :=
  {t.set s k with node := ⟨phase,t.node.team.put s head⟩}

theorem chose (ok : t.stopped s = false) : t.choose s = s := by
  cases s <;> simp [choose,ok]

theorem chooses (more : t.done = false) (s : Side) : t.stopped (t.choose s) = false := by
  cases l : t.stopped .left <;> cases r : t.stopped .right <;> cases s <;> simp_all [choose,done]

theorem selecting (t : Timer p) (ok : t.stopped s = false) : t.done = false := by cases s <;> simp [done,ok]

@[simp] theorem setting : (t.set s k).wait_ s = k := by simp [set]
@[simp] theorem posting : (t.post s stage head k).wait_ s = k := by simp [post]
theorem other (ne : r ≠ s) : (t.set s k).wait_ r = t.wait_ r := by simp [set,ne]
end Timer

abbrev Closed (cfg : Config) (seed : UInt64) (last : Last) (nodes : List (Node p)) :=
  Joined.Network.Closed (finished last) (edge cfg seed) nodes

inductive Action (cfg : Config) (seed : UInt64) (t : Timer p) (side : Side) : Timer p → List Recipe → Prop
  | local_ (left : t.wait_ side = k+1) : Action cfg seed t side (t.set side k) []
  | event (ready : t.wait_ side = 0) (expected : Recipe.forecast cfg seed t.phase side = some (r,phase))
      (issued : advance (t.top side) r = some at_) :
      Action cfg seed t side (t.post side phase at_.next.head at_.next.length) [r]

inductive Tour (cfg : Config) (seed : UInt64) : Timer p → List Nat → List Recipe → Timer p → Prop
  | nil : Tour cfg seed t [] [] t
  | next (step_ : Action cfg seed t (t.choose (priority tick)) u ops) (rest : Tour cfg seed u ticks rs v) :
      Tour cfg seed t (tick::ticks) (ops++rs) v

theorem Tour.append (a : Tour cfg seed t xs ops u) (b : Tour cfg seed u ys more v) :
    Tour cfg seed t (xs++ys) (ops++more) v := by
  induction a with
  | nil => exact b
  | next one _ ih => simpa [List.append_assoc] using Tour.next one (ih b)

def start {c : Cursor p} (f : Fork c) : Timer p :=
  ⟨⟨.entry,pair f⟩,fun s => match s with | .left => (pathLeft f).length | .right => (pathRight f).length⟩

end Vive.C.Sync.Source
