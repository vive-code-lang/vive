-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Retirement
import Vive.Core.Check.Flow.Edits

/-! The issuer writes only changed windows. The frame rule reinstalls
    the value at each returned slot. Their sweeps produce the same frame. -/
namespace Vive.Core.Check.Flow.Retirement

variable {f : Live} {i : Nat} {ends : List Nat}

theorem Direct.origin (h : Direct f ends i) (on : Active f ends i) :
    ∃ k, remainingParents f ends f[i]!.parents = [k] ∧ Typing.promote f ends i = .borrowed k := by
  rcases h with off | ⟨j,k,rfl,ne,link,parent⟩
  · rw [off] at on; contradiction
  exact ⟨k,transferred link parent ne,rebased link parent⟩

abbrev Edit (f : Live) := Option {out : Live // out.size = f.size}
def image (v : Edit f) := (v.getD ⟨f,rfl⟩).val

private def keep (f : Live) (ends : List Nat) (out : Live) := ∀ i, Active f ends i = false → out[i]! = f[i]!

private def install (f : Live) (ends : List Nat) (out : Live) (i : Nat) :=
  out.setIfInBounds i (Typing.promote f ends i)

private theorem reinstall (s : Live) (i : Nat) : s.setIfInBounds i s[i]! = s := by
  by_cases h : i < s.size
  · simp [Array.setIfInBounds,h,getElem!_pos s i h]
  simp [Array.setIfInBounds,h]

private theorem unchanged (initial : keep f ends now) (off : Active f ends i = false) : install f ends now i = now := by
  rw [install,inactive off,←initial _ off,reinstall]

private theorem preserve (initial : keep f ends now) : keep f ends (install f ends now i) := by
  intro j inactive_
  by_cases same : i = j
  · cases same; rw [unchanged initial inactive_]; exact initial _ inactive_
  unfold install
  rw [←Array.set!_eq_setIfInBounds,set_cell,if_neg (fun h => same h.1)]
  exact initial _ inactive_

private theorem swept {step : Nat → Edit f → Id (ForInStep (Edit f))} {xs : List Nat} (a : Edit f)
    (init : keep f ends (image a))
    (work : ∀ i ∈ xs, ∀ v, keep f ends (image v) →
      ∃ u, step i v = .yield u ∧ image u = install f ends (image v) i) :
    image (forIn xs a step).run = xs.foldl (install f ends) (image a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨u,eq,updated⟩ := work x List.mem_cons_self _ init
    rw [List.forIn_cons,eq,List.foldl_cons,←updated]
    exact ih u (updated ▸ preserve init) (fun j mem => work _ (.tail _ mem))

private theorem empty (xs : List Nat) : xs.foldl (install f []) f = f := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have off : Active f [] i = false := by simp [Active]
    rw [List.foldl_cons,unchanged (fun _ _ => rfl) off,ih]

theorem logical (g : Typing.Env) (f : Live) (op : Op) :
    Typing.retire g f op = (Typing.returnedWindows g).foldl (install f (Typing.endingSlots op)) f := by
  unfold Typing.retire
  dsimp only
  split
  · rename_i none_
    rw [List.isEmpty_iff.mp none_,empty]
  rfl

private theorem no_end {op : Op} (group : ∀ ids, op ≠ .endLoans ids) (drop : ∀ i, op ≠ .drop i) :
    Typing.endingSlots op = [] := by
  cases op <;> first | rfl | exact (group _ rfl).elim | exact (drop _ rfl).elim

theorem agree (ready : Ready g f op) : image (retireWindows (Typing.returnedWindows g) f op) = Typing.retire g f op := by
  rw [logical]
  unfold retireWindows
  by_cases nobody : (Typing.returnedWindows g).isEmpty
  · rw [List.isEmpty_iff.mp nobody]; rfl
  simp only [if_neg nobody,pure_bind,bind_pure]
  split
  all_goals try solve
    | rw [no_end (by assumption) (by assumption),empty]
      rfl
  all_goals
    apply swept none (fun _ _ => rfl)
    intro i mem old kept
    dsimp only
    split
    · rename_i active_
      obtain ⟨k,found,eq⟩ := (ready i mem).origin active_
      simp only [Typing.endingSlots] at found eq
      rw [found]
      refine ⟨_,rfl,?_⟩
      simp only [image,install,Typing.endingSlots,eq,Array.set!_eq_setIfInBounds]
      rfl
    · rename_i off
      exact ⟨old,rfl,(unchanged kept (Bool.eq_false_iff.mpr off)).symm⟩

end Vive.Core.Check.Flow.Retirement
