-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.External
import ViveProofs.Effects.Package.Transport.Import

/-! Procedure order lists exactly the keys in the catalog. Before
    closure this includes requests. After closure each listed name
    has a resolved member, including the external decoded headers. -/
namespace ViveProofs.Effects.Package.Headers
open Vive.Surface Vive.Surface.Package
open Catalog (lookup)
open Std (HashMap)
open Vive.Core.Result (bind_ok)

def Listed (m : Interface) := ∀ n, n ∈ m.order ↔ lookup m n ≠ (none,none)

def Indexed (m : Interface) := ∀ n, n ∈ m.order ↔ n ∈ m.members

theorem listed (start : Listed m) (step : Catalog.Extends m xs out ts) : Listed out := by
  intro n
  rw [←Array.mem_toList,step.order,List.mem_append,Array.mem_toList,start]
  by_cases added : n ∈ xs.map Catalog.Entry.name
  · have present : lookup out n ≠ (none,none) := fun h => step.separate h added
    simp [added,present]
  · simp [added,step.keep n added]

theorem occupied : lookup m n ≠ (none,none) ↔ n ∈ m.members ∨ n ∈ m.forwards := by
  by_cases has : n ∈ m.members <;> simp [lookup,has]

theorem indexed (catalog : Listed m) (done_ : Closed s m out) : Indexed out := by
  intro n
  have ord := congrArg Interface.order done_.header
  rw [ord,catalog,occupied]
  constructor
  · intro hit
    have exists_ : ∃ f, Resolves s m n f := by
      rcases hit with member | alias
      · exact ⟨_,.member (HashMap.getElem?_eq_some_getElem (h' := member))⟩
      · exact done_.ready _ alias
    obtain ⟨f,res⟩ := exists_
    simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,(done_.member _ _).mpr res]
  · intro has
    exact ((done_.member _ _).mp (HashMap.getElem?_eq_some_getElem (h' := has))).declared

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem supplied (src : Manifest.Admitted o r b) : Listed b.catalog := by
  obtain ⟨_,items,_,extra,_⟩ := src.directory
  exact listed (listed (by simp [Listed,Manifest.base,lookup]) items) extra

def Decoded (m : Interface) := Indexed m ∧ m.forwards = {}

private theorem initial (pass : baseFromApi j = .ok m) : Decoded m := by
  unfold baseFromApi at pass
  repeat' first
    | obtain ⟨_,_,pass⟩ := bind_ok pass
    | split at pass
    | (cases pass; simp [Decoded,Indexed])

private theorem inserted {m : Interface} (h : Decoded m) (ok : m.insertMember f = .ok out) : Decoded out := by
  obtain ⟨_,_,_,rfl⟩ := Signatures.Loading.inserted ok
  refine ⟨fun n => ?_,h.2⟩
  simp only [Array.mem_push,h.1 n,HashMap.mem_insert,beq_iff_eq]
  exact or_comm.trans (or_congr_left eq_comm)

private theorem fold {step : Interface → Lean.Json → Result Interface} {xs : Array Lean.Json}
    (ok : xs.foldlM step a = .ok b) (src : Decoded a)
    (good : ∀ r j t, Decoded r → step r j = .ok t → Decoded t) : Decoded b := by
  rw [←Array.foldlM_toList] at ok
  generalize xs.toList = rows at ok
  induction rows generalizing a with
  | nil => cases ok; exact src
  | cons x xs ih =>
    obtain ⟨_,read,run⟩ := bind_ok ok
    exact ih (good _ _ _ src read) run

theorem decoded (ok : Interface.fromApi j = .ok m) : Decoded m := by
  obtain ⟨_,_,_,_,_,base,_,members,_,req,final_⟩ := Signatures.Loading.read ok
  have all_ := fold members (initial base) (by
    intro m item _ valid read
    obtain ⟨_,_,step⟩ := bind_ok read
    exact inserted valid step)
  have before := fold req all_ (by
    intro m _ _ valid pass
    obtain ⟨_,_,_,_,rfl⟩ := Signatures.required pass
    exact valid)
  refine fold final_ before ?_
  intro m _ _ valid pass
  obtain ⟨_,_,pass⟩ := bind_ok pass
  obtain ⟨_,step,pass⟩ := bind_ok pass
  cases pass
  have previous := inserted valid step
  exact previous

theorem acquired (cap : Manifest.Captured o pkg ordinary specs docs trace i) (known : Known i.scope m) : Indexed m := by
  by_cases own : m.origin ∈ i.localModules
  · obtain ⟨u,mem,id_⟩ := (Inference.Package.Workers.local_iff ..).mp own
    have owner := cap.exported.2.1.loaded _ mem
    unfold Known at owner known
    rw [id_] at owner
    cases Option.some.inj (known.symm.trans owner)
    obtain ⟨b,src,done_⟩ := cap.public_source mem
    exact indexed (supplied (cap.catalog.admitted _ src)) done_
  obtain ⟨_,_,ok⟩ := cap.dependency known own
  exact (decoded ok).1

end ViveProofs.Effects.Package.Headers
