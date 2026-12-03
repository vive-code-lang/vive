-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Imports.Catalog

namespace ViveProofs.Imports
open Vive.Source
open Vive.Source.Reachable
open Vive.Surface.Frame (CodeGroup)
open Std

open Vive.Surface.Frame (Codes Callables)

theorem overlay (base added : Codes) (name : String) :
    (base.includeDirect added).direct[name]? = (added.direct[name]? <|> base.direct[name]?) := by
  unfold Codes.includeDirect
  cases hit : added.direct[name]? with
  | some g =>
    exact HashMap.getElem?_insertMany_list_of_mem (beq_self_eq_true name)
      HashMap.distinct_keys_toList (HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)
  | none =>
    apply HashMap.getElem?_insertMany_list_of_contains_eq_false
    apply Bool.eq_false_iff.mpr
    intro present
    have bad := List.contains_iff_mem.mp present
    obtain ⟨⟨k,v⟩,mem,rfl⟩ := List.mem_map.mp bad
    rw [HashMap.mem_toList_iff_getElem?_eq_some,hit] at mem
    contradiction

def direct (headers : Headers) (deps : List String) (initial : FrameInterface) :=
  deps.foldl (fun env file => env.importFields (headers.getD file {})) initial

theorem local_or_direct (read : (direct headers deps base).codes.direct[name]? = some g) :
    base.codes.direct[name]? = some g ∨ ∃ file ∈ deps, exports headers file name = some g := by
  induction deps generalizing base with
  | nil => exact .inl read
  | cons d ds ih =>
    rcases ih read with first | ⟨p,mem,ok⟩
    · change (base.codes.includeDirect (headers.getD d {}).codes).direct[name]? = _ at first
      rw [overlay] at first
      cases choose : (headers.getD d {}).codes.direct[name]? with
      | none => exact .inl (by simpa [choose] using first)
      | some candidate =>
        have eq : candidate = g := by simpa [choose] using first
        exact .inr ⟨d,by simp,eq ▸ choose⟩
    · exact .inr ⟨p,by simp [mem],ok⟩

theorem indirect_inherited (headers : Headers) (deps : List String) (base : FrameInterface) :
    (direct headers deps base).codes.indirect = base.codes.indirect := by
  induction deps generalizing base with
  | nil => rfl
  | cons d ds ih => exact ih (base.importFields (headers.getD d {}))

/-- A path from this caller leads to the file declaring this family. -/
def Visible (deps : Imports) (headers : Headers) (caller family : String) (g : CodeGroup) : Prop :=
  ∃ origin, Path deps caller origin ∧ exports headers origin family = some g

theorem Visible.unique (cat : Catalog headers index) (a : Visible deps headers f name g)
    (b : Visible deps headers f name h) : g = h := by
  obtain ⟨p,_,left⟩ := a
  obtain ⟨q,_,right⟩ := b
  rw [←cat] at left right
  exact congrArg Prod.snd (Option.some.inj (left.symm.trans right))

def scope (deps : Imports) (headers : Headers) (origins : CodeOrigins) (file : String) (calls : Callables) :=
  (FrameInterface.importProviders calls (deps.getD file []) headers origins
      (Thunk.mk fun _ => reachableFiles deps file)).includeProvider (headers.getD file {})

theorem scope_direct (deps : Imports) (headers : Headers) (origins : CodeOrigins) (file name : String) :
    (scope deps headers origins file calls).codes.direct[name]? =
      (exports headers file name <|> (direct headers (deps.getD file []) {calls}).codes.direct[name]?) := by
  unfold scope FrameInterface.importProviders FrameInterface.includeProvider FrameInterface.importFields
  dsimp only
  split <;> exact overlay _ _ _

theorem scope_direct_visible (read : (scope deps headers origins f calls).codes.direct[name]? = some g) :
    Visible deps headers f name g := by
  rw [scope_direct] at read
  cases local_ : exports headers f name with
  | some v =>
    have eq : v = g := by simpa [local_] using read
    exact ⟨f,.here,eq ▸ local_⟩
  | none =>
    rw [local_] at read
    rcases local_or_direct read with start | ⟨p,link,get⟩
    · simp at start
    · exact ⟨p,.edge .here link,get⟩

end ViveProofs.Imports
