-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Packed

/-! A word may first split at a group separator and then expand to
    grammar terminals. Compose these steps without losing the boundaries
    of the original source words. -/
namespace ViveProofs.CoreSyntax.Ebnf

theorem pack_flatten (xs : List (List String)) : pack xs.flatten = pack (xs.map pack) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change pack (x ++ xs.flatten) = pack ([pack x] ++ xs.map pack)
    rw [pack_append,pack_append,pack_one,ih]

/-- Keep the exact join of every word's terminals. -/
def Blocks (words terms : List String) := ∃ rows : List (List String), rows.map pack = words ∧ rows.flatten = terms

namespace Blocks
theorem plain (ws) : Blocks ws ws := by
  induction ws with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨rows,h,rfl⟩ := ih
    exact ⟨[w]::rows,by simp [h],rfl⟩

theorem append (a : Blocks ws ts) (b : Blocks vs us) : Blocks (ws ++ vs) (ts ++ us) := by
  obtain ⟨rows,rfl,rfl⟩ := a
  obtain ⟨more,rfl,rfl⟩ := b
  exact ⟨rows ++ more,by simp,by simp⟩

theorem packed (ts) : Blocks [pack ts] ts := ⟨[ts],rfl,by simp⟩

theorem trans (first : Blocks ws xs) (second : Blocks xs ys) : Blocks ws ys := by
  obtain ⟨parts,rfl,rfl⟩ := first
  induction parts generalizing ys with
  | nil => exact second
  | cons w ws ih =>
    obtain ⟨more,shape,rfl⟩ := second
    obtain ⟨head,tail,rfl,key,rest⟩ := List.map_eq_append_iff.mp shape
    have one : Blocks [pack w] head.flatten := by rw [←key,←pack_flatten]; exact packed _
    simpa using one.append (ih ⟨tail,rest,rfl⟩)

end Blocks
end ViveProofs.CoreSyntax.Ebnf
