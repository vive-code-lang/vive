-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Measure.Code

/-! At every length scan boundary the accumulated size plus
    the combined width of the untouched rows is the required
    capacity. Overflow discards the partial size. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Measure

variable {r : Measure} {i a : Nat} {p : Checked} {q : CheckedProc} (s : Shape q)
local notation "m" => r.src.mem
local notation "go" => run p r.src.policy q m
include s
private theorem next (part : r.src.entries.drop i=x::xs) (fits : a<2^64) :
    go (n+6) 7 (r.work i a l z)=
      go n (if a+size x<2^64 then 13 else 18) (r.work i a (val (size x)) (val (a+size x))) := by
  have here : i<r.count := r.src.below part
  rw [step (s.site 7) (more (Nat.le_of_lt here)),decide_eq_true here,if_pos rfl,
    step (s.site 8) (loan part),if_pos rfl,step (s.site 9) read_,if_pos rfl,step (s.site 10) end_,if_pos rfl,
    step (s.site 11) add,if_pos rfl,step (s.site 12) (test fits (r.src.resident part))]
  simp
private theorem cycle (part : r.src.entries.drop i=x::xs) (fit : a+size x<2^64) :
    go (n+9) 7 (r.work i a l z)=go n 7 (r.work (i+1) (a+size x) (val (size x)) (val (a+size x))) := by
  rw [next s part (by omega),if_pos fit,step (s.site 13) move,if_pos rfl,step (s.site 14) bump,if_pos rfl]
  exact jump (s.site 15)
private theorem overflow (part : r.src.entries.drop i=x::xs) (fit : a<2^64) (big : ¬a+size x<2^64) :
    Returns p r.src.policy 8 ⟨q,7,r.work i a l z⟩ m false (r.args none) m := by
  let l' := val (size x)
  let z' := val (a+size x)
  have done : Returns p r.src.policy 1 ⟨q,19,r.clear i l' z'⟩ m false (r.args none) m := ⟨_,ret (s.site 19),rfl⟩
  have start : go 8 7 (r.work i a l z)=go 1 19 (r.clear i l' z') := by
    rw [next s part fit,if_neg big]
    exact step (s.site 18) reset
  exact done.before start
private theorem close (h : i=r.count) :
    Returns p r.src.policy 2 ⟨q,7,r.work i a l z⟩ m true (r.args (val a)) m := by
  have stop := more (r:=r) (a:=a) (l:=l) (z:=z) (show i≤r.count by omega)
  rw [decide_eq_false (show ¬i<r.count by omega)] at stop
  exact ⟨_,(step (s.site 7) stop).trans (ret (s.site 17)),rfl⟩
theorem scan (xs : List Row) (rest : r.src.entries.drop i=xs) (idx : i≤r.count)
    (acc : a+weight xs=r.total) (fit : a<2^64) :
    Returns p r.src.policy (2+9*xs.length) ⟨q,7,r.work i a l z⟩ m r.okay (r.args r.out) m := by
  induction xs generalizing a i l z with
  | nil =>
    change a=r.total at acc
    have atEnd : r.count≤i := by simpa [count,Rows.len] using rest
    have h : r.okay=true := decide_eq_true (acc ▸ fit)
    rw [out,h,if_pos rfl,←acc];exact close s (by omega)
  | cons x xs ih =>
    have idx' : i+1≤r.count := r.src.below rest
    rw [weight,←Nat.add_assoc] at acc
    by_cases h : a+size x<2^64
    · have done := ih (l:=val (size x)) (z:=val (a+size x)) (r.src.tail rest) idx' acc h
      rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc]
      exact done.before (cycle s rest h)
    · have large : r.okay=false := decide_eq_false (show ¬r.total<2^64 by omega)
      rw [out,large]
      exact (overflow s rest fit h).extend (by simp;omega)
end Measure
end Joining

end Vive.Core.Reference.Library.Collection
