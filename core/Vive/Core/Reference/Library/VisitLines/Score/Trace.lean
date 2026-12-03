-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Score.Result

/-! The public status and weights can be read directly from
    the initial byte windows. The last callback of a failed
    scan is the first line exceeding the limit. -/
namespace Vive.Core.Reference.Library.VisitLines.Score

variable {lim : UInt64} {xs : List ByteView} {c : Config}

def All (lim : UInt64) (xs : List ByteView) := ∀ v ∈ xs, count v ≤ lim

theorem all_iff : All lim xs ↔ rest lim xs = [] := by
  induction xs with
  | nil => simp [All,rest]
  | cons v xs ih =>
    have both : All lim (v::xs) ↔ count v ≤ lim ∧ All lim xs := by simp [All]
    rw [both,ih]
    unfold rest
    rw [List.dropWhile_cons]
    by_cases ok : count v ≤ lim <;> simp [fits,ok]

theorem accepts (h : All lim xs) :
    result c lim xs = some (weighted c c.first xs + row c c.first xs.length) := by
  have empty_ := all_iff.mp h
  have ok : accepted lim xs = xs := by
    have append_ : accepted lim xs ++ rest lim xs = xs := List.takeWhile_append_dropWhile ..
    rwa [empty_,List.append_nil] at append_
  simp [result,amount,ok,empty_]

theorem refuses : result c lim xs = none ↔ ¬All lim xs := by
  rw [all_iff]
  unfold result amount
  cases rest lim xs <;> simp

private theorem length_record : (record c lim before xs).length = xs.length := by
  induction xs generalizing before <;> simp [record, *]

theorem record_at (h : xs[i]? = some v) :
    (record c lim before xs)[i]? = some (note c lim (row c before i) v true) := by
  induction xs generalizing i before with
  | nil => simp at h
  | cons head tail ih =>
    cases i with
    | zero => simp at h; rw [←h,row_zero]; rfl
    | succ i => simp only [record,List.getElem?_cons_succ,ih h,shifted]

theorem nth (h : (accepted lim xs)[i]? = some v) :
    (survey c lim before total m xs).turns[i]? = some (note c lim (row c before i) v true) := by
  have bound := (List.getElem?_eq_some_iff.mp h).1
  simp only [survey,List.getElem?_append,length_record,if_pos bound,record_at h]

theorem rejected (waiting : rest lim xs = v::vs) :
    let i := (accepted lim xs).length
    count v > lim ∧ xs[i]? = some v ∧
      (survey c lim before total m xs).turns[i]? = some (note c lim (row c before i) v false) ∧
      (survey c lim before total m xs).turns.length = i+1 := by
  have split_ : accepted lim xs ++ rest lim xs = xs := List.takeWhile_append_dropWhile ..
  rw [waiting] at split_
  have pos : xs[(accepted lim xs).length]? = some v := by
    conv => lhs; arg 1; rw [←split_]
    simp
  have bad : fits lim v = false := by
    unfold rest at waiting
    clear split_ pos
    induction xs with
    | nil => cases waiting
    | cons a as ih =>
      rw [List.dropWhile_cons] at waiting
      cases ok : fits lim a <;> simp only [ok,Bool.false_eq_true,↓reduceIte] at waiting
      · cases waiting; exact ok
      · exact ih waiting
  refine ⟨?_,pos,?_,?_⟩
  · have h : ¬count v ≤ lim := of_decide_eq_false bad
    rw [UInt64.le_iff_toNat_le] at h
    exact show lim.toNat < (count v).toNat by omega
  · simp [survey,waiting,notice,List.getElem?_append,length_record]
  · simp [survey,waiting,notice,length_record]

theorem Plan.replay (b : Plan src p q) (enough : b.callback.bound ≤ fuel) :
    let val := result b.config lim (views m data)
    Transfer.Replays (b.binding.driver policy fuel) p policy q (operands data lim) m log val.isSome
      (resultSlots data lim val) (log ++ (initial b.config lim m data).turns) :=
  (b.response (b.supplied enough)).replays b.binding.coherent

end Vive.Core.Reference.Library.VisitLines.Score
