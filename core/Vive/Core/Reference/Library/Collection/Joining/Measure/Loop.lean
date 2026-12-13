-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Measure.Code

/-! The public result remains vacant until every addition fits.
    The unprocessed rows account for the rest of the total. -/
namespace Vive.Core.Reference.Library.Collection.Joining.Measure
variable {r : Measure} {i a : Nat} {p : Checked} {q : CheckedProc} (s : Shape q)
local notation "m" => r.src.mem
local notation "go" => run p r.src.policy q m
include s

private theorem next (part : r.src.entries.drop i = x::xs) (fits : a < 2^64) :
    go (n+6) 9 (r.work i a l z) =
      go n (if a+size x < 2^64 then 15 else 20) (r.work i a (val (size x)) (val (a+size x))) := by
  have here : i < r.count := r.src.below part
  rw [step (s.site 9) (more (Nat.le_of_lt here)),decide_eq_true here,if_pos rfl,
    step (s.site 10) (loan part),if_pos rfl,step (s.site 11) read_,if_pos rfl,step (s.site 12) end_,if_pos rfl,
    step (s.site 13) add,if_pos rfl,step (s.site 14) (test fits (r.src.resident part))]
  simp
private theorem cycle (part : r.src.entries.drop i = x::xs) (fit : a+size x < 2^64) :
    go (n+9) 9 (r.work i a l z) =
      go n 9 (r.work (i+1) (a+size x) (val (size x)) (val (a+size x))) := by
  rw [next s part (by omega),if_pos fit,step (s.site 15) move,if_pos rfl,step (s.site 16) bump,if_pos rfl]
  exact jump (s.site 17)
private theorem close (h : i = r.count) :
    Returns p r.src.policy 3 ⟨q,9,r.work i a l z⟩ m true (r.args (val a)) m := by
  have stop := more (r:=r) (a:=a) (l:=l) (z:=z) (Nat.le_of_eq h)
  rw [decide_eq_false (show ¬i < r.count by omega)] at stop
  let v := (r.work i a l z).set! 2 (val a)
  have store : runOp r.src.policy (r.work i a l z) m (.set 2 (.reg 4)) = .ok ⟨true,v,m⟩ := rfl
  exact ⟨v,(step (s.site 9) stop).trans ((step (s.site 18) store).trans (ret (s.site 19))),rfl⟩
theorem scan (xs : List Row) (rest : r.src.entries.drop i = xs) (idx : i ≤ r.count)
    (acc : a+weight xs = r.total) (fit : a < 2^64) :
    Returns p r.src.policy (3+9*xs.length) ⟨q,9,r.work i a l z⟩ m r.okay (r.args r.out) m := by
  induction xs generalizing a i l z with
  | nil =>
    change a = r.total at acc
    have atEnd : r.count ≤ i := by simpa [count,Rows.len] using rest
    have h : r.okay = true := decide_eq_true (acc ▸ fit)
    rw [out,h,if_pos rfl,←acc]
    exact close s (Nat.le_antisymm idx atEnd)
  | cons x xs ih =>
    have idx' : i+1 ≤ r.count := r.src.below rest
    rw [weight,←Nat.add_assoc] at acc
    by_cases h : a+size x < 2^64
    · have done := ih (l:=val (size x)) (z:=val (a+size x)) (r.src.tail rest) idx' acc h
      rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc]
      exact done.before (cycle s rest h)
    · have large : r.okay = false := decide_eq_false (show ¬r.total < 2^64 by omega)
      rw [out,large]
      have denied := next (p:=p) (l:=l) (z:=z) (n:=1) s rest fit
      rw [if_neg h] at denied
      have done : Returns p r.src.policy 1 ⟨q,20,r.work i a (val (size x)) (val (a+size x))⟩ m false (r.args none) m :=
        ⟨_,ret (s.site 20),rfl⟩
      exact (done.before denied).extend (by simp;omega)
end Vive.Core.Reference.Library.Collection.Joining.Measure
