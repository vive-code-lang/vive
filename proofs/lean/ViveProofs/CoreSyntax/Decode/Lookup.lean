-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Position
import ViveProofs.CoreSyntax.Decode.Prepared
import Std.Data.HashMap.Lemmas

/-! The checking pass builds its address table from the body labels.
    Its hash lookup agrees with the association-list lookup used by
    earlier elaboration. Source names are unique at the body boundary. -/
namespace ViveProofs.CoreSyntax.Decode
open Vive.Core
open Body (Address visible)
open Vive.Frontend.Body (start)

abbrev index (labels : List Address) : Labels :=
  labels.foldr (fun (name,pc) table => table.insert name pc) {}

private theorem skip {name : String} {pc : Nat} (no : name ≠ n) :
    ((n,pc) :: xs).lookup name = xs.lookup name := by
  rw [List.lookup,beq_eq_false_iff_ne.mpr no]

theorem index_lookup (labels : List Address) (name : String) : (index labels)[name]? = labels.lookup name := by
  induction labels with
  | nil => simp [index]
  | cons entry rest ih =>
    obtain ⟨n,i⟩ := entry
    change ((index rest).insert n i)[name]? = _
    rw [Std.HashMap.getElem?_insert,ih]
    by_cases eq : n = name
    · subst n; simp
    · simp [eq,skip (Ne.symm eq)]

theorem Label.mem (h : Label (index labels) name pc) : (name,pc) ∈ labels := by
  rw [Label,index_lookup,List.lookup_eq_some_iff] at h
  obtain ⟨_,_,rfl,_⟩ := h
  simp

private theorem unique_lookup {labels : List Address} (keys : (labels.map Prod.fst).Nodup)
    (mem : (name,pc) ∈ labels) : labels.lookup name = some pc := by
  induction labels with
  | nil => cases mem
  | cons entry rest ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp keys
      obtain ⟨id,loc⟩ := entry
      have no : name ≠ id := fun eq => fresh (List.mem_map.mpr ⟨(name,pc),tail,eq⟩)
      rw [skip no]; exact ih distinct tail

theorem visible_lookup (labels : List Address) (known : Header.Name name) :
    (visible labels).lookup name = labels.lookup name := by
  unfold visible
  induction labels with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨n,i⟩ := entry
    by_cases eq : name = n
    · subst n
      simp [(Grammar.Lexical.name_iff name true).mpr known]
    · cases valid : Vive.Identifier.valid n true <;> simp [valid,skip eq,ih]

theorem address_iff (unique : ((visible labels).map Prod.fst).Nodup) (known : Header.Name name) :
    Label (index labels) name pc ↔ (name,pc) ∈ visible labels := by
  constructor
  · exact fun h => Body.visible_iff.mpr ⟨h.mem,known⟩
  · intro mem
    rw [Label,index_lookup,← visible_lookup labels known]
    exact unique_lookup unique mem

theorem position_iff (empty : p.labels = []) (h : Vive.Frontend.Body.read resolve records fields loc p body = .ok q)
    (known : Header.Name name) :
    Label (index q.labels) name pc ↔ Body.Position resolve records fields (start p) body.toList name pc := by
  have built := Body.finished h
  have unique : ((visible q.labels).map Prod.fst).Nodup := by
    rw [built.order,empty]
    exact built.unique
  rw [address_iff unique known,Body.read_positions empty h]

end ViveProofs.CoreSyntax.Decode
