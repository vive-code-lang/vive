-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Bindings

/-! A group contributes its members to a signature. Explicitly
    typed individual slots and their result mentions survive
    expansion in their original spelling. Generated names are
    source identifiers or hidden forms of such identifiers. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Source (Field Formal Signature Exit)
open Vive.Frontend.Layouts (hiddenName)

def Individual (before after_ : Exit) := ∀ w ∈ before.fields, ¬marked '%' w → w ∈ after_.fields

private theorem carried (o : Output fs who ns x y) : Individual x y := by
  intro w mem off
  obtain ⟨_,⟨parts,rows,rfl⟩,rfl⟩ := o
  obtain ⟨_,m,piece⟩ := rows.target mem
  rcases piece with ⟨_,sel,_⟩ | ⟨_,_,rfl⟩
  · exact False.elim (off sel.marker)
  · exact List.mem_flatten.mpr ⟨_,m,List.mem_cons_self⟩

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
  refine ⟨fun _ mem _ => entry.formal mem,?_,carried yes,carried no⟩
  intro f mem
  obtain ⟨_,_,t⟩ := pairs.member mem
  exact generated c keys t

end ViveProofs.CoreSyntax.Schemas.Groups
