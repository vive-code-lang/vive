-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Policy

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

def Generated (n : String) := Header.Name n ∨ ∃ fr k, Header.Name fr ∧ Header.Name k ∧ n = hiddenName fr k

theorem generated (ns : Option String) (fr : Vive.FrameSyntax.Frame) (owner : Header.Name fr.name)
    (key : Header.Name n) : Generated (binding ns fr n) := by
  unfold binding Vive.Frontend.Layouts.physical
  split
  · exact .inr ⟨_,_,owner,key,rfl⟩
  · exact .inl key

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
  rcases e with ⟨_,rfl,_⟩ | ⟨_,_,shape,_,row,yes,no,_⟩
  · exact .refl ok
  have entry := Entry.of_parts shape row
  refine ⟨fun _ mem _ => entry.formal mem,?_,carried yes,carried no⟩
  intro f mem
  rcases entry.origin (Layouts.Index.formal_iff.mp mem) with raw | ⟨_,u,_,_,_,chosen,hit,eq⟩
  · exact .inl (ok _ raw).1
  cases Field.slot.inj eq
  have frame := (chosen.original c).1.ready
  exact generated ns u.frame frame.name (frame.fields _ (List.mem_of_getElem? hit))

end ViveProofs.CoreSyntax.Schemas.Groups
