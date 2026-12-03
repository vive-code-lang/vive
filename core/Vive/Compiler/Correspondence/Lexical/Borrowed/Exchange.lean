-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.ReplayEdits

/-! Replaying two edit sequences over disjoint writable locations
    commutes exactly. If each action also preserves the other's
    readable locations, the actions can execute in either order. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Borrowed.Writes

def context (m : Memory) := {m with regions := #[]}

@[simp] theorem context_replay (xs : Edits) (m : Memory) : context (replay xs m) = context m := by
  induction xs generalizing m with
  | nil => rfl
  | cons x _ ih => exact ih (x.apply m)

@[simp] theorem count_replay (xs : Edits) (m : Memory) : (replay xs m).regions.size = m.regions.size := by
  induction xs generalizing m with
  | nil => rfl
  | cons x _ ih => rw [first_edit,ih]; simp [Change.apply,putByte]

private theorem bytes {b c : ByteArray} (h : ∀ i : Nat, b.data[i]? = c.data[i]?) : b = c := by
  have e := Array.ext_getElem? h
  cases b; cases c; cases e; rfl

private theorem memory {m n : Memory} (cnt : m.regions.size = n.regions.size)
    (ctx : context m = context n) (fields : ∀ r i, byte m r i = byte n r i) : m = n := by
  have regions : m.regions = n.regions := by
    apply Array.ext cnt
    intro r hr hs
    apply bytes
    intro i
    simpa [byte,hr,hs] using fields r i
  exact congr (congrArg (fun (m : Memory) rs => {m with regions := rs}) ctx) regions

private theorem point (h : byte m r i = byte n r i) (xs : Edits) :
    byte (replay xs m) r i = byte (replay xs n) r i := by
  induction xs generalizing m n with
  | nil => exact h
  | cons x _ ih => apply ih; rw [Change.cell,Change.cell,h]

theorem reorder (x : confined a xs) (y : confined b ys) (sep : apart a b) :
    replay ys (replay xs m) = replay xs (replay ys m) := by
  apply memory (by simp) (by simp)
  intro r i
  by_cases hit : a r i
  · rw [other y (sep _ _ hit)]
    exact point (other y (sep _ _ hit)).symm xs
  · rw [other x hit]
    exact point (other x hit) ys

theorem apart.symm (h : apart a b) : apart b a := fun r i hb ha => h r i ha hb

structure Independent (ra wa rb wb : Area) : Prop where
  first : apart ra wb
  second : apart rb wa
  owned : apart wa wb

theorem Independent.symm (h : Independent ra wa rb wb) : Independent rb wb ra wa :=
  ⟨h.second,h.first,h.owned.symm⟩

theorem exchange (h : Independent ra wa rb wb) (first : Replays ra wa x m s) (second : Replays rb wb y s t) :
    ∃ u, y m u ∧ x u t := by
  obtain ⟨xs,a,rfl,left⟩ := first
  obtain ⟨ys,b,rfl,right⟩ := second
  refine ⟨replay ys m,right _ (fun r i hr => other a (h.second r i hr)),?_⟩
  rw [reorder a b h.owned]
  exact left _ (disjoint b h.first)

end Borrowed.Writes

end Vive.Compiler.Correspondence.Lexical
