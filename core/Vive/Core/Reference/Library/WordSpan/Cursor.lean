-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSpan.Model

/-! Interpret each cursor by combining its accumulator with the
    unread suffix. An early sum overflow cannot be repaired by
    later unsigned words. Counting is bounded by the length. -/
namespace Vive.Core.Reference.Library.WordSpan

open Adapter
structure Cursor (q : Operation) where
  r : Request
  i : Nat
  le : i ≤ r.xs.size
  acc : Nat
  fit : acc < 2^64
  count : q = .count → acc ≤ i
  saved : Slots

namespace Cursor
variable {q : Operation}
def begin (q : Operation) (r : Request) (saved : Slots) : Cursor q :=
  ⟨r,0,Nat.zero_le _,0,by decide,fun _ => Nat.le_refl _,saved⟩
def result (x : Cursor q) := eval q x.r.key ((items x.r.xs).drop x.i) x.i x.acc
def cell (x : Cursor q) := get x.r.xs x.i
def hit (x : Cursor q) := x.cell = x.r.key
instance (x : Cursor q) : Decidable x.hit := inferInstanceAs (Decidable (_ = _))
def active (x : Cursor q) := x.i < x.r.xs.size
instance (x : Cursor q) : Decidable x.active := inferInstanceAs (Decidable (_ < _))
def plus (x : Cursor q) := x.acc+x.cell.toNat
def added (x : Cursor q) := if q = .total then x.plus else if q = .count ∧ x.hit then x.acc+1 else x.acc
def test (x : Cursor q) := if q = .total then decide (x.plus < 2^64) else decide x.hit
def continues (q : Operation) (b : Bool) := match q with | .total => b | .count => true | .find => !b

theorem fit_pos (x : Cursor q) : x.i < 2^64 := Nat.lt_of_le_of_lt x.le x.r.fits
theorem countFit (x : Cursor .count) (more : x.active) : x.acc+1 < 2^64 := by
  have h := x.count rfl
  have n := x.r.fits
  unfold active at more; omega

def next (x : Cursor q) (on : x.active) (c : continues q x.test) (saved : Slots) : Cursor q where
  r := x.r
  i := x.i+1
  le := on
  acc := x.added
  fit := by
    cases q
    · exact of_decide_eq_true c
    · simp only [added,reduceCtorEq,true_and,↓reduceIte]
      split
      · exact x.countFit on
      · exact x.fit
    · simpa [added] using x.fit
  count eq := by
    subst q
    have h := x.count rfl
    simp [added]; split <;> omega
  saved

theorem stays (x : Cursor q) (on : x.active) (c : continues q x.test) (saved) :
    (x.next on c saved).result = x.result := by
  let tail := (items x.r.xs).drop (x.i+1)
  change eval q x.r.key tail (x.i+1) x.added = eval q x.r.key ((items x.r.xs).drop x.i) x.i x.acc
  rw [rest x.r.xs on]
  change _ = eval q x.r.key (x.cell :: tail) x.i x.acc
  cases q
  · simp [eval,added,plus,sum,Nat.add_assoc]
  · by_cases yes : x.cell=x.r.key <;> simp [eval,added,hit,List.count_cons,yes] <;> omega
  · have no : x.cell ≠ x.r.key := by simpa [continues,test,hit] using c
    simp only [eval,List.idxOf?_cons,beq_iff_eq,no,↓reduceIte]
    cases tail.idxOf? x.r.key <;> simp; omega

theorem ended (x : Cursor q) (h : ¬x.active) : x.result = if q = .find then none else some x.acc := by
  have no : (items x.r.xs).length ≤ x.i := by rw [length]; exact Nat.le_of_not_gt h
  rw [result,List.drop_of_length_le no]
  cases q <;> simp [eval,checked,sum,x.fit]

theorem overflow (x : Cursor .total) (on : x.active) (no : x.test=false) : x.result = none := by
  have big : 2^64 ≤ x.acc+x.cell.toNat := Nat.le_of_not_gt (of_decide_eq_false no)
  rw [result,rest x.r.xs on]
  change checked (x.acc+(x.cell.toNat+sum _)) = none
  exact if_neg (by omega)
theorem found (x : Cursor .find) (on : x.active) (yes : x.test=true) : x.result = some x.i := by
  have hit_ : get x.r.xs x.i=x.r.key := of_decide_eq_true yes
  rw [result,rest x.r.xs on]; simp [eval,hit_,List.idxOf?_cons]
end Cursor

inductive Step where | done | more (ok : Bool)
  deriving DecidableEq
def step (x : Cursor q) := if x.active then Step.more x.test else .done
theorem stopped (h : step x = .done) : ¬x.active := by
  unfold step at h; split at h <;> first | contradiction | assumption
theorem active (h : step x = .more b) : x.active ∧ x.test = b := by
  unfold step at h; split at h
  · exact ⟨by assumption,Step.more.inj h⟩
  · contradiction

inductive Phase where | start | loop (s : Step)
  deriving DecidableEq
def Input (q : Operation) : Phase → Type
  | .start => Request
  | .loop s => Sample (step (q := q)) s
def node (x : Cursor q) : Input q (.loop (step x)) := ⟨x,rfl⟩
def cursor (q : Operation) : (k : Phase) → Input q k → Cursor q | .start,r => Cursor.begin q r #[] | .loop _,x => x.val
def potential (q : Operation) : (k : Phase) → Input q k → Nat
  | .start,r => r.xs.size+2
  | .loop _,x => x.val.r.xs.size-x.val.i+1
def goal (q : Operation) (k : Phase) (x : Input q k) : Flow.End Slots Memory :=
  let y := cursor q k x
  ⟨ok q y.result,out q y.r y.result,y.r.mem⟩

end Vive.Core.Reference.Library.WordSpan
