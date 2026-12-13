-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Check

namespace Vive.Compiler.Correspondence.Iteration
open Core Reference Frame Frame.Order

theorem privateSlot.stable (h : privateSlot s i = true) (inserted : allowed s pc op = true) :
    Homes.stable op i = true := by
  simp only [privateSlot,Bool.and_eq_true,Array.all_eq_true] at h
  have aux := (Bool.and_eq_true_iff.mp inserted).1
  unfold transfer at aux
  split at aux
  case h_1 | h_2 =>
    obtain ⟨p,in_,same⟩ := Array.any_eq_true.mp (Bool.and_eq_true_iff.mp aux).1
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    have := h.1.1 p in_
    simp_all [Homes.stable,Core.Range.preservesSlot,Core.Range.writtenSlots]
  case h_3 fields =>
    have apart : i ∉ fields := by
      intro yes
      have got := List.all_eq_true.mp aux i yes
      have released : transfer s (.endLoans [i]) := by simpa [transfer] using got
      simp [released] at h
    simp [Homes.stable,Core.Range.preservesSlot,Core.Range.writtenSlots,apart]
  case h_4 | h_5 =>
    obtain ⟨st,in_,same⟩ := Array.any_eq_true.mp (Bool.and_eq_true_iff.mp aux).2
    have other := h.2 st in_
    split at same <;> simp_all [Homes.stable,Core.Range.preservesSlot,Core.Range.writtenSlots,
      Core.ObjectOp.slotWrites,Core.ObjectOp.destination,ne_comm]
  case h_6 => contradiction

theorem targets (step : Performs g decl policy s op sample ok t) :
    targetEvent sample = targetOp op := by
  cases step with
  | primitive run | denied run =>
    unfold targetOp
    split <;> first | contradiction | rfl
  | scheduled event => cases event <;> rfl
  | declined | returned => rfl

theorem size (step : Performs g decl policy s op sample ok t) : t.size = s.size := by
  cases step with
  | primitive raw => exact run_size raw
  | scheduled event => exact event.size
  | returned => simp [restoreArgs_size,moveArgs_size]
  | denied | declined => rfl

theorem stable (step : Performs g decl policy s op sample ok t) (kept : Homes.stable op i = true) :
    t[i]? = s[i]? := by
  cases step with
  | primitive raw => exact Homes.sameSlot raw kept
  | scheduled event => cases event <;> first | rfl | contradiction
  | returned => exact Core.Range.call_other _ _ _ _ (by simpa [Homes.stable] using kept)
  | denied | declined => rfl

theorem stableWord (step : Performs g decl policy s op sample ok t) (kept : Homes.stable op i = true) :
    readArg t (.reg i) = readArg s (.reg i) := by
  simp [readArg,liveAt,stable step kept]

theorem possible (ran : Performs g dec policy s op sample ok t) (fail : ok = false) : refuses g op = true := by
  have actual := ran.enabled fail
  unfold refuses
  split
  case h_2 => simpa only [Bool.not_false,Bool.true_and] using actual
  cases ran with
  | denied h => contradiction
  | scheduled event => cases event
  | primitive raw =>
    obtain ⟨w,_,done⟩ := Result.bind_ok raw
    cases done
    contradiction

theorem set_index (step : Performs g decl policy s (.set i first) sample ok t) :
    ∃ x, readArg s first = .ok x ∧ t = s.set! i (some (.word x)) := by
  cases step with
  | denied h => contradiction
  | scheduled event => cases event
  | primitive raw =>
    obtain ⟨w,held,done⟩ := Result.bind_ok raw
    cases done
    exact ⟨w,held,rfl⟩

theorem test_index (inclusive : Bool)
    (step : Performs g decl policy s (.cmp (if inclusive then .le else .lt) (.reg i) (.reg b)) sample ok t) :
    ∃ x y, readArg s (.reg i) = .ok x ∧ readArg s (.reg b) = .ok y ∧
      t = s ∧ ok = decide (x.toNat < endAt inclusive y) := by
  cases step with
  | denied h => contradiction
  | scheduled event => cases event
  | primitive raw =>
    obtain ⟨x,left,more⟩ := Result.bind_ok raw
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    cases done
    refine ⟨x,y,left,right,rfl,?_⟩
    cases inclusive <;> simp [IR.Cmp.eval,endAt,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] <;> omega

theorem binary_words (performed : Performs g d policy s (.bin f dst a b) sample ok t) :
    ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ t = s.set! dst (some (.word (f.eval x y))) := by
  cases performed with
  | primitive raw =>
    obtain ⟨x,left,more⟩ := Result.bind_ok raw
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    cases done
    exact ⟨x,y,left,right,rfl⟩
  | denied h => contradiction
  | scheduled event => cases event

theorem next_index (step : Performs g decl policy s (.bin .add i arg (.lit 1)) sample ok t)
    (held : readArg s arg = .ok x) : t = s.set! i (some (.word (x+1))) := by
  obtain ⟨_,_,found,unit_,after⟩ := binary_words step
  cases Except.ok.inj (found.symm.trans held)
  cases unit_
  exact after

theorem word_slot (read : readArg s (.reg i) = .ok index) : s[i]! = some (.word index) := by
  obtain ⟨v,held,done⟩ := Result.bind_ok read
  cases v <;> cases done
  simp only [liveAt] at held
  split at held
  · cases held
    by_cases fits : i < s.size
    · simp_all [getElem!_pos]
    · simp [Array.getElem?_eq_none (Nat.le_of_not_gt fits)] at *
  · contradiction

theorem read_index {s : Slots} (inside : i < s.size) (x : UInt64) :
    readArg (s.set! i (some (.word x))) (.reg i) = .ok x := by
  simp only [readArg,liveAt_set_self inside,bind,Except.bind,pure,Except.pure]

theorem read_limit (apart : i ≠ j) (x : UInt64) :
    readArg (s.set! i (some (.word x))) (.reg j) = readArg s (.reg j) := by
  simp only [readArg,liveAt_set_other apart]

end Vive.Compiler.Correspondence.Iteration
