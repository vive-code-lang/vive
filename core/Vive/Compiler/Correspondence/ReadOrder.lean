-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Observations

/-! Earlier values must survive all intervening operands. Check every
    predecessor, including jumps from outside the expression. This uses
    the actual write footprints, independently of the parser's speculation
    about possible later edits. -/
namespace Vive.Compiler.Correspondence.Frame.ReadUse
open Core Reference Order
variable {initial : Slots}

private theorem unchanged (run : Performs g dec policy s op sample ok t) (kept : Homes.stable op i = true) :
    liveAt t i = liveAt s i := by
  suffices t[i]? = s[i]? by simp only [liveAt,this]
  cases run with
  | primitive h => exact Homes.sameSlot h kept
  | scheduled h => exact Homes.sameScheduled h kept
  | denied | declined => rfl
  | returned =>
    exact Range.call_other _ _ _ _ (by simpa [Homes.stable] using kept)

private theorem preservedSize (run : Performs g dec policy s op sample ok t) : t.size = s.size := by
  cases run with
  | primitive raw => exact run_size raw
  | scheduled ok => exact ok.size
  | denied | declined => rfl
  | returned => simp [moveArgs_size,restoreArgs_size]

private theorem arity (past : Order.Authored p dec policy initial i s log) : s.size = initial.size := by
  induction past with
  | start => rfl
  | jump _ _ h => exact h
  | act _ _ act h | localTransfer _ _ act h => exact (preservedSize act).trans h

abbrev Copy (op : Op) (dst src : Nat) := op = .set dst (.reg src) ∨ op = .scalar dst (.copy src)

private theorem copied (h : Performs g dec policy s op sample ok t)
    (copy : Copy op dst src) (bound : dst < s.size) : liveAt t dst = liveAt s src := by
  rcases copy with rfl | rfl
  all_goals
    cases h
    case denied eligible => cases eligible
    case scheduled event => cases event
  all_goals
    rename_i ran
    obtain ⟨_,get,step⟩ := Result.bind_ok ran
    obtain ⟨v,value,eq⟩ := Result.bind_ok get
  · cases v <;> simp [throw,pure,Except.pure] at eq
    cases eq
    cases step
    rw [value]
    exact liveAt_set_self bound _
  · cases eq
    cases step
    rw [value]
    exact liveAt_set_self bound _

abbrev Begins (r : ReadUse) (op : Op) :=
  (r.place = r.saved ∧ Homes.stable op r.saved = true) ∨ Copy op r.saved r.place

def Protects (r : ReadUse) (i : Nat) : Instr → Prop
  | .jump j => during r j → during r i ∨ i = r.start ∧ r.place = r.saved
  | .step op y n => (during r y ∨ during r n) →
    (during r i ∧ Homes.stable op r.saved = true) ∨ (i = r.start ∧ r.Begins op)
  | _ => True

instance : Decidable (Protects r i ins) := by
  cases ins <;> unfold Protects <;> infer_instance

abbrev Valid (r : ReadUse) (p : Order.Program) (size : Nat) :=
  r.start < r.stop ∧ r.saved < size ∧
    ∀ i ∈ List.range p.schedule.code.size, r.Protects i p.schedule.code[i]!

def certify (p : Order.Program) (size : Nat) : Result (PLift (∀ r ∈ p.script.reads, r.Valid p size)) :=
  if ok : ∀ r ∈ p.script.reads, r.Valid p size then .ok ⟨ok⟩
  else .error "an earlier scalar operand may change while evaluating the later operands"

private theorem Valid.atPC (v : Valid r p size) (site : p.read pc = some ins) : r.Protects pc ins := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp site
  simpa only [getElem!_pos p.schedule.code pc bound,eq] using v.2.2 pc (List.mem_range.mpr bound)

/-- In the very same execution history, the value presented at the use
    is the one held before the later operands ran. -/
theorem Valid.saved (v : Valid r p initial.size) (member : r ∈ p.script.reads)
    (ran : Order.Authored p dec policy initial i s log) (inside : during r i) :
    ∃ xs u, xs <+: log ∧ Order.Authored p dec policy initial r.start u xs ∧
      liveAt s r.saved = liveAt u r.place := by
  induction ran with
  | start => simp [during] at inside
  | jump prior hit ih =>
    rcases v.atPC hit inside with previous|⟨rfl,eq⟩
    · exact ih previous
    · exact ⟨_,_,by simp,prior,by rw [eq]⟩
  | act prior hit effect ih =>
    have corridor := v.atPC hit
    have move := corridor (by split at inside <;> first | exact .inl inside | exact .inr inside)
    rcases move with ⟨previous,safe⟩|⟨rfl,begin_⟩
    · obtain ⟨xs,u,pref,seen,same⟩ := ih previous
      exact ⟨xs,u,pref.trans (List.prefix_append ..),seen,(unchanged effect safe).trans same⟩
    · refine ⟨_,_,List.prefix_append ..,prior,?_⟩
      rcases begin_ with ⟨eq,safe⟩|copy
      · rw [eq]; exact unchanged effect safe
      · exact copied effect copy (by rw [arity prior]; exact v.2.1)
  | localTransfer _ permit effect ih =>
    obtain ⟨xs,u,pref,seen,same⟩ := ih inside
    have safe := of_decide_eq_true (Bool.and_eq_true_iff.mp permit).2
    exact ⟨xs,u,pref.trans (List.prefix_append ..),seen,(unchanged effect (safe _ member inside)).trans same⟩

end Vive.Compiler.Correspondence.Frame.ReadUse
