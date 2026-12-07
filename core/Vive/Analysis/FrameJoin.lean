-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! The pointwise join of two frames often leaves most of the new
    frame unchanged. Preserve that storage without changing the solver
    or its independent check of every edge. -/
namespace Vive.Analysis.FrameJoin

/-- If the incoming fact is already unknown, the edit can skip reading
    the old slot. Returning `none` keeps the incoming fact. -/
abbrev Edit (α : Type) := (Unit → α) → α → Option α

abbrev Exact (joinSlot : α → α → α) (edit : Edit α) :=
  ∀ a b, (edit (fun _ => a) b).getD b = joinSlot a b

/-- The caller proves that each optional edit computes the specified join. -/
abbrev zipWith (joinSlot : α → α → α) (edit : Edit α) (_ : Exact joinSlot edit)
    (left right : Array α) : Array α :=
  left.zipWith joinSlot right

variable {α : Type} (joinSlot : α → α → α) (edit : Edit α)

@[inline] private def replace (xs : Array α) (i : Nat) (change : Option α) (has : i < xs.size := by get_elem_tactic) :=
  match change with
  | none => xs
  | some v => xs.set i v

private theorem replace_eq (xs : Array α) (i v hi) : replace xs i v hi = xs.setIfInBounds i (v.getD xs[i]) := by
  cases v <;> simp [replace,Array.setIfInBounds,hi]

/-- Weaken only the incoming slots that retain more information than
    both predecessors support. An unchanged frame stays shared. -/
@[specialize] private def weaken (old : Array α) : (n : Nat) → (row : Array α) → n ≤ old.size → n ≤ row.size → Array α
  | 0, row, _, _ => row
  | i+1, row, hl, hr =>
    let next := replace row i (edit (fun _ => old[i]) row[i])
    weaken old i next (by omega) (by simp [next,replace_eq]; omega)

private theorem weaken_slot (ok : Exact joinSlot edit) (l r : Array α) (same : l.size = r.size)
    (n) (bound : n ≤ r.size) (i) :
    (weaken edit l n r (by omega) bound)[i]? = if i < n then (l.zipWith joinSlot r)[i]? else r[i]? := by
  induction n generalizing r with
  | zero => simp [weaken]
  | succ n ih =>
    have hl : n < l.size := by omega
    have hr : n < r.size := by omega
    let x := joinSlot l[n] r[n]
    let next := r.setIfInBounds n x
    have size : next.size = r.size := by simp [next]
    have eq : weaken edit l (n+1) r (by omega) bound = weaken edit l n next (by omega) (by omega) := by
      simp only [weaken,replace_eq,ok l[n] r[n],next,x]
    rw [eq,ih next (by omega) (by omega)]
    by_cases atN : i = n
    · subst i
      simp [next,Array.getElem?_zipWith,hl,hr,x]
    have other : next[i]? = r[i]? := Array.getElem?_setIfInBounds_ne (Ne.symm atN)
    have lt : (i < n+1) = (i < n) := propext (by omega)
    simp only [lt,Array.getElem?_zipWith,other]

@[inline] private def joinShared (_ : Exact joinSlot edit) (left right : Array α) : Array α :=
  if h : left.size = right.size then weaken edit left right.size right (by omega) (by omega)
  else left.zipWith joinSlot right

@[csimp] private theorem join_eq_shared : @zipWith = @joinShared := by
  funext α joinSlot edit ok l r
  unfold zipWith joinShared
  split
  · rename_i h
    apply Array.ext_getElem?
    intro i
    rw [weaken_slot joinSlot edit ok l r h _ (by omega)]
    split
    · rfl
    · simp [Array.getElem?_zipWith, getElem?_neg r i (by omega)]
  · rfl

end Vive.Analysis.FrameJoin
