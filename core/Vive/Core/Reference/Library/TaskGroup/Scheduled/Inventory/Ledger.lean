-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Spec

/-! Reordering the live credits preserves the physical state.
    A transfer can consume its own credits with the rest
    of the ledger acting as a frame. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory

open Claim (Request Cells)
open Dialogue (Method)
open SharedCell (full)
open Provider.Shared (Cell install)
variable {f : Method p dst} {u : Scope} {start : Request}
variable {cs ds need give : Ledger} {s : Scene} {raised : Bool} {v : Value}

private theorem one (h : xs = [] ∨ xs = [v]) (p : xs.Perm ys) : xs = ys := by
  rcases h with rfl|rfl
  · exact p.nil_eq
  · exact p.singleton_eq

theorem Position.unique (h : Position f policy flag fresh job xs seen) (p : xs.Perm ys) : xs = ys := by
  cases h <;> first | exact p.nil_eq | exact p.singleton_eq

theorem Sound.guard_perm (sound : Sound f start raised s cs) (h : cs.Perm ds) : held cs = held ds :=
  one sound.guard_ (h.filterMap guard)

theorem Sound.perm (sound : Sound f start raised s cs) (h : cs.Perm ds) : Sound f start raised s ds := by
  have held_ := sound.guard_perm h
  have same (i : Nat) : jobsAt i cs = jobsAt i ds := (sound.position i).unique (h.filterMap (pending i))
  have marked_ : cs.any marked = true → ds.any marked = true := by
    simp only [List.any_eq_true,h.mem_iff]; exact id
  exact ⟨sound.unstarted,sound.fixed,held_ ▸ sound.guard_,fun i => same i ▸ sound.position i,
    fun x hx => sound.evidence x (h.mem_iff.mpr hx),fun up => (sound.cause up).imp_right (·.imp_left marked_)⟩

theorem Coupled.perm (sound : Coupled f u start raised s cs m h) (p : cs.Perm ds) :
    Coupled f u start raised s ds m h := by
  refine ⟨sound.toSound.perm p,sound.toLocalized,sound.cells,?_⟩
  rw [sound.state]
  simp only [project,scope,p.countP_eq,sound.toSound.guard_perm p]

theorem Sound.exchange (sound : Sound f start raised s (need ++ cs))
    (guards : held (give ++ cs) = [] ∨ held (give ++ cs) = [payload start s])
    (jobs : ∀ i, jobsAt i need = jobsAt i give) (flags : need.any marked = give.any marked)
    (evidence_ : ∀ x ∈ give, Evidence s raised x) : Sound f start raised s (give ++ cs) := by
  refine ⟨sound.unstarted,sound.fixed,guards,?_,?_,?_⟩
  · intro i
    have h := sound.position i
    simp only [jobsAt,List.filterMap_append] at h ⊢
    rw [←show give.filterMap _ = need.filterMap _ from (jobs i).symm] at h
    exact h
  · intro x hx
    rcases List.mem_append.mp hx with own | rest
    · exact evidence_ x own
    · exact sound.evidence x (List.mem_append.mpr (.inr rest))
  · simpa only [List.any_append,flags] using sound.cause

theorem Sound.exclusive (sound : Sound f start raised s (c::cs)) (has : guard c = some v) :
    v = payload start s ∧ held cs = [] := by
  simpa [held,List.filterMap_cons,has] using sound.guard_

theorem Sound.head (sound : Sound f start raised s (x::cs)) : Evidence s raised x := sound.evidence x (by simp)

theorem Sound.tail (sound : Sound f start raised s (x::cs)) (c) (member : c ∈ cs) : Evidence s raised c :=
  sound.evidence c (by simp [member])

theorem Localized.stored (local_ : Localized start m) : Localized start (storeArena m start.pool cells) := by
  refine ⟨local_.frame,fun i ne => ?_⟩
  simpa [storeArena,Std.HashMap.getElem?_insert,Ne.symm ne] using local_.others i ne

theorem Coupled.found (sound : Coupled f u start raised s cs m h) : m.arenas[start.pool]! = s.cells := by
  simp [Std.HashMap.getElem!_eq_get!_getElem?,sound.cells]

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory
