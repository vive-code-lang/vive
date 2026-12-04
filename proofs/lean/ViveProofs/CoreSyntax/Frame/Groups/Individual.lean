-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Bindings

/-! A group contributes its members to a signature. Explicitly
    typed individual slots and their result mentions survive
    expansion in their original spelling. Generated names are
    source identifiers or hidden forms of such identifiers. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Source (Field Formal Signature Exit)
open Vive.Frontend.Layouts (hiddenName groupNames)
open Vive.FrameSyntax (hidden)
open Vive.FrameCalls (Proc)
open Layouts (Matches)

private theorem accessible (c : Collection ms fs) (who : Proc) (pairs : Matches (Trace fs ns) who.slots args)
    (allow : Admissible fs who w) : binding (groupNames fs who) (fieldName w) = fieldName w := by
  unfold binding
  cases found : who.slots.find? (·.name == fieldName w) with
  | none =>
    have miss : (groupNames fs who).lookup (fieldName w) = none := by
      rw [table,List.lookup_eq_none_iff]
      intro pair m
      obtain ⟨x,here,rfl⟩ := List.mem_map.mp m
      have skip := List.find?_eq_none.mp found _ here
      exact bne_iff_ne.mpr fun eq => skip (beq_iff_eq.mpr eq.symm)
    simp [miss]
  | some slot =>
    have first := first_iff.mp found
    have plain : hidden fs who slot = none := by
      cases h : hidden fs who slot with
      | none => rfl
      | some brand => exact False.elim (allow slot first _ ((hidden_iff c).mp h))
    obtain ⟨_,_,t⟩ := pairs.target (List.mem_of_find?_eq_some found)
    have name_ := Trace.key c t
    obtain ⟨_,_,nonempty,_⟩ := name_.first
    have full : slot.name.isEmpty = false := (Text.filled _).mpr (by rw [nonempty]; simp)
    rw [writes first,internal,output,plain]
    simpa [full] using first.1

def Individual (before after_ : Exit) := ∀ w ∈ before.fields, ¬marked '%' w → w ∈ after_.fields

private theorem carried (c : Collection ms fs) (pairs : Matches (Trace fs ns) who.slots args)
    (names_ : ns = groupNames fs who) (o : Output fs who ns x y) : Individual x y := by
  intro w mem off
  obtain ⟨_,⟨parts,rows,rfl⟩,rfl⟩ := o
  obtain ⟨_,m,piece⟩ := rows.target mem
  rcases piece with ⟨_,sel,_⟩ | ⟨_,allow,rfl⟩
  · exact False.elim (off sel.marker)
  · refine List.mem_flatten.mpr ⟨_,m,?_⟩
    rw [names_,retains_word (accessible c who pairs allow)]
    exact List.mem_cons_self

def Generated (n : String) := Header.Name n ∨ ∃ k, Header.Name k ∧ n = hiddenName k

private theorem generated (schemas : Collection ms fs) (ks : Protocol.Groups.Substitution ns)
    (trace : Trace fs ns slot f) : Generated f.name := by
  cases trace with
  | plain valid _ => exact .inl valid
  | @member _ u i x selected hit =>
    have good := (selected.original schemas).1.ready.toProper.fields _ (List.mem_of_getElem? hit)
    rcases ks x.name with plain | ⟨_,encoded⟩
    · exact .inl (by simpa [formal,plain] using good)
    · exact .inr ⟨x.name,good,encoded⟩

structure Individuals (a b : Signature) : Prop where
  typed : ∀ f ∈ a.formals, f.type.isSome → f ∈ b.formals
  names : ∀ f ∈ b.formals, Generated f.name
  yes : Individual a.ok b.ok
  no : Individual a.err b.err

theorem Individuals.refl (ok : Fields s) : Individuals s s :=
  ⟨fun _ h _ => h,fun _ m => .inl (ok _ (Layouts.Index.formal_iff.mp m)).1,
    fun _ h _ => h,fun _ h _ => h⟩

theorem Expansion.individuals (e : Expansion fs path p q ns) (c : Collection ms fs) (ok : Fields p.frame) :
    Individuals p.frame q.frame := by
  rcases e with ⟨_,rfl,_⟩ | ⟨_,layout,source,bindings_,entry,yes,no,_⟩
  · exact .refl ok
  have pairs := mirrored c ok source entry
  have keys := Protocol.Groups.substitution c pairs bindings_
  have table_ := bindings_.trans (table ..).symm
  refine ⟨fun _ mem _ => entry.formal mem,?_,carried c pairs table_ yes,carried c pairs table_ no⟩
  intro f mem
  obtain ⟨_,_,t⟩ := pairs.member mem
  exact generated c keys t

end ViveProofs.CoreSyntax.Schemas.Groups
