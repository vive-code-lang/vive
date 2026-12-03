-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Observations

/-! A finite history has a consistent set of observation points for
    all live operands. Reads made at the same position use the same
    frame. Reads at successive live positions have ordered prefixes,
    including when a loop visits the same position multiple times. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference
variable {g : Checked} {d : Proc} {fetch : Nat → Option Instr} {extra : Nat → Op → Bool}
  {policy : RunPolicy} {initial : Slots}

theorem Performs.size (run : Performs g d policy s op sample ok t) : t.size = s.size := by
  cases run with
  | primitive raw => exact run_size raw
  | scheduled ok => exact ok.size
  | denied | declined => rfl
  | returned => simp [moveArgs_size,restoreArgs_size]

theorem History.size (past : History g d fetch extra policy initial i s log) : s.size = initial.size := by
  induction past with
  | start => rfl
  | jump _ _ h => exact h
  | act _ _ op h | localTransfer _ _ op h => exact op.size.trans h

inductive Edge (g : Checked) (d : Proc) (fetch : Nat → Option Instr) (extra : Nat → Op → Bool)
    (policy : RunPolicy) : Nat → Slots → Nat → Slots → Prop
  | jump (hit : fetch i = some (.jump j)) : Edge g d fetch extra policy i s j s
  | act (hit : fetch i = some (.step op y n)) (ran : Performs g d policy s op event ok t) :
      Edge g d fetch extra policy i s (if ok then y else n) t
  | insert (allowed : extra i op = true) (ran : Performs g d policy s op event ok t) :
      Edge g d fetch extra policy i s i t

structure Checkpoint where
  first : Nat
  last : Nat
  value : Nat → Slots → Result Value

abbrev Checkpoint.live (p : Checkpoint) (i : Nat) := p.first ≤ i ∧ i ≤ p.last

/-- A value may occupy different storage at different positions.
    A visit strictly inside its lifetime must come from a live
    predecessor holding the same value. -/
def Checkpoint.Valid (p : Checkpoint) (width : Nat) (step : Nat → Slots → Nat → Slots → Prop) :=
  ∀ {i j s t}, s.size = width → step i s j t → p.first < j → j ≤ p.last →
    p.live i ∧ p.value j t = p.value i s

structure Visit where
  slots : Slots
  events : List Event

abbrev Observed (p : Checkpoint) (here : Nat) (state : Visit) (seen : Visit)
    (past : Nat → Slots → List Event → Prop) :=
  past p.first seen.slots seen.events ∧ seen.events <+: state.events ∧
    p.value here state.slots = p.value p.first seen.slots

structure Points (valid : Checkpoint → Prop) (past : Nat → Slots → List Event → Prop)
    (pc : Nat) (state : Visit) (seen : Nat → Visit) : Prop where
  at_ : ∀ p, valid p → p.live pc → Observed p pc state (seen p.first) past
  ordered : ∀ p q, valid p → valid q → p.live pc → q.live pc → p.first ≤ q.first →
    (seen p.first).events <+: (seen q.first).events

def replacement (seen : Nat → Visit) (index : Nat) (after : Visit) := fun k => if k = index then after else seen k

theorem Points.extend {i j : Nat} {before after : Visit} {step} {past}
    (prev : Points (fun p => p.Valid width step) past i before seen)
    (size : before.slots.size = width) (edge : step i before.slots j after.slots)
    (at_ : past j after.slots after.events) (le : before.events <+: after.events) :
    Points (fun p => p.Valid width step) past j after (replacement seen j after) := by
  let next := fun k => if k = j then after else seen k
  have one : ∀ p : Checkpoint, p.Valid width step → p.live j → Observed p j after (next p.first) past := by
    intro p valid live
    by_cases hit : p.first = j
    · rw [show next p.first = after by simp [next, hit]]
      unfold Observed
      rw [hit]
      exact ⟨at_,by simp,rfl⟩
    · obtain ⟨earlier,eq⟩ := valid size edge (Nat.lt_of_le_of_ne live.1 hit) live.2
      obtain ⟨run,pre,held⟩ := prev.at_ p valid earlier
      rw [show next p.first = seen p.first by simp [next,hit]]
      exact ⟨run,pre.trans le,eq.trans held⟩
  change Points _ _ _ _ next
  refine ⟨one,?_⟩
  intro p q hp hq lp lq order
  by_cases hit : q.first = j
  · rw [show next q.first = after by simp [next,hit]]
    exact (one p hp lp).2.1
  · have lt := Nat.lt_of_le_of_ne lq.1 hit
    have lt' := Nat.lt_of_le_of_lt order lt
    have a := (hp size edge lt' lp.2).1
    have b := (hq size edge lt lq.2).1
    simpa [next,Nat.ne_of_lt lt',hit] using prev.ordered p q hp hq a b order

/-- Simultaneous lexical observations for the actual event sequence.
    The witnesses are its ordered prefixes, independent of any choice
    of operands to query afterwards. -/
theorem History.pointsHere (h : History g d fetch extra policy initial i slots log) :
    ∃ seen, Points (fun p => p.Valid initial.size (Edge g d fetch extra policy))
      (History g d fetch extra policy initial) i ⟨slots,log⟩ seen ∧ seen i = ⟨slots,log⟩ := by
  induction h with
  | start =>
    refine ⟨fun _ => ⟨initial,[]⟩,⟨?_,by simp⟩,rfl⟩
    intro p _ live
    unfold Observed
    rw [Nat.eq_zero_of_le_zero live.1]
    exact ⟨.start,by simp,rfl⟩
  | jump prior hit ih =>
    obtain ⟨s,spec,_⟩ := ih
    exact ⟨_,spec.extend prior.size (.jump hit) (.jump prior hit) (by simp),by simp [replacement]⟩
  | act prior hit op ih =>
    obtain ⟨s,spec,_⟩ := ih
    exact ⟨_,spec.extend prior.size (.act hit op) (.act prior hit op) (List.prefix_append ..),by simp [replacement]⟩
  | localTransfer prior allowed op ih =>
    obtain ⟨s,spec,_⟩ := ih
    exact ⟨_,spec.extend prior.size (.insert allowed op) (.localTransfer prior allowed op) (List.prefix_append ..),by simp [replacement]⟩

theorem History.points (h : History g d fetch extra policy initial i slots log) :
    ∃ seen, Points (fun p => p.Valid initial.size (Edge g d fetch extra policy))
      (History g d fetch extra policy initial) i ⟨slots,log⟩ seen := by
  obtain ⟨seen,spec,_⟩ := h.pointsHere
  exact ⟨seen,spec⟩

def Checkpoint.join (a b : Checkpoint) : Checkpoint :=
  ⟨a.first,b.last,fun i => if i ≤ a.last then a.value i else b.value i⟩

theorem Checkpoint.join_left (a b : Checkpoint) (le : i ≤ a.last) :
    (a.join b).value i = a.value i := by simp [join,le]

theorem Checkpoint.join_right (a b : Checkpoint) (eq : a.value a.last = b.value a.last) (le : a.last ≤ i) :
    (a.join b).value i = b.value i := by
  by_cases h : a.last = i
  · subst i; rw [join_left a b le,eq]
  · simp [join,show ¬ i ≤ a.last by omega]

theorem Checkpoint.Valid.join {a b : Checkpoint} (first : a.Valid width step) (later : b.Valid width step)
    (order : a.first ≤ a.last) (next : b.first = a.last) (finish : b.first ≤ b.last)
    (eq : a.value a.last = b.value a.last) : (a.join b).Valid width step := by
  intro i j s t size edge before after
  change a.first < j at before
  change j ≤ b.last at after
  change (a.first ≤ i ∧ i ≤ b.last) ∧ _
  by_cases le : j ≤ a.last
  · obtain ⟨⟨st,en⟩,same⟩ := first size edge before le
    rw [a.join_left b le,a.join_left b en]
    exact ⟨⟨st,by omega⟩,same⟩
  · obtain ⟨⟨st,en⟩,same⟩ := later size edge (by omega) after
    rw [a.join_right b eq (i:=j) (by omega),a.join_right b eq (i:=i) (by omega)]
    exact ⟨⟨by omega,en⟩,same⟩

end Vive.Compiler.Correspondence.Frame.Order
