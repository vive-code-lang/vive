-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Binding

/-! Each physical line loses at most its leading margin. Its tokens
    retain their widths, lexical origins, gaps and adjacencies. -/
namespace ViveProofs.Parser.Layout.Template
open Vive.Surface
open Frame.RowBinding (dedentFrom dedent)

/-- The shift after reading the first i tokens. -/
def shift (ts : Array Token) (removed : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if i ≠ 0 ∧ ts[i-1]!.line = ts[i]!.line then shift ts removed i
           else min removed (ts[i]!.column-1)

def positioned (ts : Array Token) (removed i : Nat) (t : Token) :=
  {t with column := t.column - shift ts removed (i+1)}

private theorem zero (ts : Array Token) (i : Nat) : shift ts 0 i = 0 := by
  induction i <;> simp [shift, *]

private theorem dedentFrom_eq (ts : Array Token) (removed i : Nat) (out : Array Token) :
    (dedentFrom ts removed i (shift ts removed i) out).toList =
      out.toList ++ (ts.toList.mapIdx (positioned ts removed)).drop i := by
  rw [dedentFrom]
  split
  · rename_i h
    dsimp only
    have amt : (if i != 0 && ts[i-1].line == ts[i].line then shift ts removed i else min removed (ts[i].column-1)) =
        shift ts removed (i+1) := by
      rw [shift]
      simp only [getElem!_pos ts i h,getElem!_pos ts (i-1) (by omega),Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    rw [amt,dedentFrom_eq,List.drop_eq_getElem_cons (show i < (ts.toList.mapIdx (positioned ts removed)).length by simpa)]
    by_cases h : shift ts removed (i+1) = 0 <;> simp [positioned,h]
  · rename_i done
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt done),List.append_nil]
termination_by ts.size-i

theorem dedent_eq (ts : Array Token) (removed : Nat) :
    (dedent ts removed).toList = ts.toList.mapIdx (positioned ts removed) := by
  unfold dedent
  split
  · rename_i eq
    have : removed = 0 := by simpa using eq
    subst removed
    apply List.ext_getElem
    · simp
    · intros; simp [positioned,zero]
  · simpa [shift] using dedentFrom_eq ts removed 0 (Array.mkEmpty ts.size)

theorem start_shift (first : i = 0 ∨ ts[i-1]!.line ≠ ts[i]!.line) :
    shift ts removed (i+1) = min removed (ts[i]!.column-1) := by
  rw [shift]
  rcases first with h|h <;> simp [h]

theorem same_shift (together : ts[i]!.line = ts[i+1]!.line) :
    shift ts removed (i+2) = shift ts removed (i+1) := by
  rw [shift]; simp [together]

private theorem withinMargin (ts : Array Token) (i removed : Nat)
    (ordered : ∀ j < i, ts[j]!.line = ts[j+1]!.line → ts[j]!.column ≤ ts[j+1]!.column) :
    shift ts removed (i+1) ≤ ts[i]!.column-1 := by
  induction i with
  | zero => rw [start_shift (.inl rfl)]; exact Nat.min_le_right ..
  | succ i ih =>
    by_cases line : ts[i]!.line = ts[i+1]!.line
    · rw [same_shift line]
      have prior := ih (fun j h => ordered j (by omega))
      have next := ordered i (by omega) line
      omega
    · rw [start_shift (.inr (by simpa using line))]
      exact Nat.min_le_right ..

theorem gaps (together : ts[i]!.line = ts[i+1]!.line)
    (ordered : ∀ j ≤ i, ts[j]!.line = ts[j+1]!.line → ts[j]!.column ≤ ts[j+1]!.column) :
    let a := positioned ts removed i ts[i]!
    let b := positioned ts removed (i+1) ts[i+1]!
    (a.endColumn = b.column ↔ ts[i]!.endColumn = ts[i+1]!.column) ∧
    (a.endColumn < b.column ↔ ts[i]!.endColumn < ts[i+1]!.column) := by
  have room := withinMargin ts i removed (fun j h => ordered j (by omega))
  have next := ordered i (Nat.le_refl _) together
  dsimp only [positioned,Token.endColumn]
  rw [same_shift together]
  omega

end ViveProofs.Parser.Layout.Template
