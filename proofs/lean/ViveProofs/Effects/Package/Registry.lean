-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Batch

/-! The closed interfaces appear in the same order in the returned
    batch and are available under their original registry keys. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package
open Std (HashMap)

theorem Coherent.enroll (h : Coherent s) (m : Interface) : Coherent (enroll s m) := by
  constructor
  · intro k mod hit
    simp only [Package.enroll,HashMap.getElem?_insert] at hit
    split at hit
    · rename_i eq
      cases Option.some.inj hit
      exact (beq_iff_eq.mp eq).symm
    · exact h.origin _ _ hit
  intro n k mem
  change k ∈ s.modules.insert m.origin m
  simp [h.names n k mem]

private theorem registry (xs : List Interface) (ok : Coherent s) :
    (xs.foldl enroll s).names = s.names ∧ Coherent (xs.foldl enroll s) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,ok⟩
  | cons m _ ih => exact ih (ok.enroll m)

theorem Batch.scope (h : Batch s sources out mods) (ok : Coherent s) : out.names = s.names ∧ Coherent out := by
  rw [h.registry]; exact Package.registry _ ok

private theorem retained (xs : List Interface) (sep : ∀ m ∈ xs, m.origin ≠ n) (scope : Scope) :
    (xs.foldl enroll scope).modules[n]? = scope.modules[n]? := by
  induction xs generalizing scope with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun _ mem => sep _ (.tail _ mem))]
    simp [enroll,HashMap.getElem?_insert,sep x (.head _)]

private theorem stored (xs : List Interface) (hit : m ∈ xs) (s : Scope) :
    ∃ u ∈ xs, u.origin = m.origin ∧ Known (xs.foldl enroll s) u := by
  induction xs generalizing m s with
  | nil => cases hit
  | cons x xs ih =>
    by_cases later : ∃ y ∈ xs, y.origin = m.origin
    · obtain ⟨y,pos,same⟩ := later
      obtain ⟨u,seen,eq,known⟩ := ih pos (enroll s x)
      exact ⟨u,.tail _ seen,eq.trans same,known⟩
    rcases List.mem_cons.mp hit with eq|mem
    · cases eq
      refine ⟨_,.head _,rfl,?_⟩
      unfold Known
      rw [List.foldl_cons,retained _ (fun y h eq => later ⟨y,h,eq⟩)]
      simp [enroll]
    · exact (later ⟨m,mem,rfl⟩).elim

theorem Batch.stored (h : Batch s sources out mods) (known : Loaded s sources) (from_ : m ∈ sources) :
    ∃ r ∈ mods, Known out r ∧ Closed s m r := by
  obtain ⟨v,p,first⟩ := h.modules.mem_left from_
  obtain ⟨r,mem,same,found⟩ := Package.stored _ (Array.mem_toList.mpr p) s
  have here := Array.mem_toList.mp mem
  obtain ⟨orig,src,claim⟩ := h.modules.mem_right here
  have key : orig.origin = m.origin := claim.origin.symm.trans (same.trans first.origin)
  have other := known _ src
  unfold Known at other
  rw [key] at other
  cases Option.some.inj (other.symm.trans (known _ from_))
  exact ⟨r,here,h.registry.symm ▸ found,claim⟩

theorem Batch.locates (h : Batch s sources out mods) (ok : Coherent s) (known : Loaded s sources)
    (from_ : m ∈ sources) (before : s.module? n = .ok m) : ∃ r ∈ mods, out.module? n = .ok r ∧ Closed s m r := by
  obtain ⟨r,mem,stored,claim⟩ := h.stored known from_
  obtain ⟨names,coh⟩ := h.scope ok
  have local_ := (module_iff ok).mp before
  exact ⟨r,mem,(module_iff coh).mpr ⟨by rw [names,claim.origin]; exact local_.1,stored⟩,claim⟩

theorem Batch.external (h : Batch s sources out mods) (different : ∀ m ∈ sources, m.origin ≠ n) :
    out.modules[n]? = s.modules[n]? := by
  rw [h.registry]
  apply retained
  intro m hit
  obtain ⟨u,member,claim⟩ := h.modules.mem_right (Array.mem_toList.mp hit)
  rw [claim.origin]
  exact different u member

/-- Each admitted package alias publishes the effects of the public
    terminal of its own nonempty chain, in both the registry and its
    corresponding closed interface. -/
theorem exported_effects (coh : Coherent s) (known : Loaded s modules) (run : closeExports s modules = .ok (out,closed))
    (source : m ∈ modules) (request : n ∈ m.forwards) (alias : m.members[n]? = none) :
    ∃ r ∈ closed, out.modules[m.origin]? = some r ∧ ∃ f owner name target, r.members[n]? = some f ∧
      Below s (owner,name) (m,n) ∧ Known s owner ∧ owner.members[name]? = some target ∧ target.public ∧
      f.effects = target.effects := by
  obtain ⟨r,mem,found,claim⟩ := (close_exports coh known run).stored known source
  exact ⟨r,mem,by rw [←claim.origin]; exact found,claim.forwarded request alias⟩

end ViveProofs.Effects.Package
