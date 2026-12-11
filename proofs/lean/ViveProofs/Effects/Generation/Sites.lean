-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Bodies
import ViveProofs.Parser.Pass

namespace ViveProofs.Effects.Generation.Sites

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

abbrev Key := Nat × Nat

variable {σ α β γ : Type}

/-- A successful step writes one site with the required projection. -/
def Writes (project : β → γ) (expected : Key → α → γ)
    (step : SiteMap β → Key → α → Pass σ (SiteMap β)) :=
  ∀ {s k v q o z}, Reads (step s k v) q o z → ∃ b, o = s.insert k b ∧ project b = expected k v

variable {project : β → γ} {expected : Key → α → γ} {step : SiteMap β → Key → α → Pass σ (SiteMap β)}

private theorem scan (h : Writes project expected step) (source : SiteMap α) (k : Key)
    (xs : List (Key × α)) (members : ∀ key v, (key,v) ∈ xs → source[key]? = some v)
    {acc : SiteMap β}
    (visited : acc[k]?.map project = source[k]?.map (expected k) ∨ ∃ v, (k,v) ∈ xs)
    (ok : Reads (xs.foldlM (fun s x => step s x.1 x.2) acc) q out z) :
    out[k]?.map project = source[k]?.map (expected k) := by
  induction xs generalizing acc q with
  | nil =>
    cases ok
    simpa using visited
  | cons item rest ih =>
    obtain ⟨key,v⟩ := item
    obtain ⟨_,_,first,tail⟩ := (reads_bind ..).mp ok
    obtain ⟨b,rfl,value⟩ := h first
    refine ih (fun a v p => members a v (.tail _ p)) ?_ tail
    by_cases same : key = k
    · subst key
      left
      simp [members k v (by simp),value]
    · simpa [Std.HashMap.getElem?_insert,same,Ne.symm same] using visited

/-- Folding the site map preserves all keys and gives the corresponding
    projected value at each one, including absent entries. -/
theorem mapped (h : Writes project expected step) (source : SiteMap α) (k : Key)
    (ok : Reads (source.foldM step {}) q out z) :
    out[k]?.map project = source[k]?.map (expected k) := by
  rw [Std.HashMap.foldM_eq_foldlM_toList] at ok
  refine scan (step := step) (project := project) (expected := expected) h source k source.toList
    (fun _ _ hit => Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hit) ?_ ok
  cases value : source[k]? with
  | none => left; simp
  | some x => exact .inr ⟨x,Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr value⟩


/-- Rebuilding a map by key retains the same support. -/
theorem rebuild (source : SiteMap α) (f : Key → α → β) (k : Key) :
    (source.fold (fun m i x => m.insert i (f i x)) ({} : SiteMap β))[k]? = source[k]?.map (f k) := by
  let step := fun (m : SiteMap β) i x => (pure (m.insert i (f i x)) : Pass Unit (SiteMap β))
  have writes : Writes id f step := by
    intro _ _ _ _ _ _ ok
    cases ok
    exact ⟨_,rfl,rfl⟩
  have read : Reads (source.foldM step {}) () (source.fold (fun m i x => m.insert i (f i x)) {}) () := by
    rw [Std.HashMap.foldM_eq_foldlM_toList, Std.HashMap.fold_eq_foldl_toList]
    simp [step,List.foldlM_pure]
  simpa using mapped (step := step) writes source k read

theorem resolved (row : Inferred) (ok : Reads row.resolveSites q xs z) (k : Key) :
    xs[k]?.map ExprInfo.call = row.exprs[k]?.map Prod.snd := by
  apply mapped (expected := fun _ item => item.2) (source := row.exprs) (ok := ok)
  rintro s site ⟨v,target⟩ before after final hit
  obtain ⟨ty,_,_,rfl,_⟩ := (by simpa using hit)
  exact ⟨⟨ty,none,target⟩,rfl,rfl⟩

end ViveProofs.Effects.Generation.Sites
