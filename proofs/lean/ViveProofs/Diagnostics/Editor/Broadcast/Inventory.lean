-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Collector

/-! Exact active ownership, coverage, comparison order and clearing of diagnostics. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

private theorem source (files : List Owner) (h : present (files.foldl merge prev) uri j) :
    present prev uri j ∨ ∃ f ∈ files, f.2.diagnostic = some (uri,j) := by
  induction files generalizing prev with
  | nil => exact .inl h
  | cons f more ih =>
    rcases ih h with old | ⟨x,mem,declared⟩
    · rcases incoming old with base | fresh
      · exact .inl base
      · exact .inr ⟨f,List.mem_cons_self,fresh⟩
    · exact .inr ⟨x,List.mem_cons_of_mem _ mem,declared⟩

private theorem remains (files : List Owner) (h : represented prev uri j) : represented (files.foldl merge prev) uri j := by
  induction files generalizing prev with
  | nil => exact h
  | cons f more ih =>
    obtain ⟨x,mem,eq⟩ := h
    exact ih ⟨x,previous mem,eq⟩

private theorem recognized {f : Owner} (files : List Owner) (mem : f ∈ files) (h : f.2.diagnostic = some (uri,j)) :
    represented (files.foldl merge prev) uri j := by
  induction files generalizing prev with
  | nil => simp at mem
  | cons a more ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact remains more (contributed_one h)
    · exact ih tail

private theorem ordered (files : List Owner) (h : distinct prev) : distinct (files.foldl merge prev) := by
  induction files generalizing prev with
  | nil => exact h
  | cons f more ih => exact ih (preserving h)

structure Inventory (server : Server) (tab : Issues) : Prop where
  owner : ∀ uri j, present tab uri j → contributed server uri j
  complete : ∀ uri j, contributed server uri j → represented tab uri j
  distinct : Broadcast.distinct tab

theorem inventory (server : Server) : Inventory server (collect server) := by
  constructor
  · intro uri j h
    rcases source server.docs.toList h with old | ⟨⟨k,f⟩,mem,diag⟩
    · simp [present,entries] at old
    · exact ⟨k,f,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,diag⟩
  · rintro uri j ⟨k,f,mem,diag⟩
    exact recognized (f := (k,f)) _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr mem) diag
  · exact ordered _ (by simp [distinct,entries])

theorem Inventory.clear (inv : Inventory s tab) : entries tab uri = #[] ↔ ∀ j, ¬contributed s uri j := by
  constructor
  · intro nil_ j has
    obtain ⟨_,mem,_⟩ := inv.complete uri j has
    simp [present,nil_] at mem
  · intro no
    apply Array.eq_empty_of_size_eq_zero
    by_cases eq : (entries tab uri).size = 0
    · exact eq
    · have bound : 0 < (entries tab uri).size := Nat.pos_of_ne_zero eq
      exact False.elim (no _ (inv.owner uri _ (Array.getElem_mem bound)))


end Broadcast

end ViveProofs.Diagnostics.Editor
