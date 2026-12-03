-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Pairs

/-! The producer's ordered lists of nested and paired locations
    enumerate precisely the non-loan fields with a declared parent. -/
namespace Vive.Core.Check.Flow.Product

open Result
open Typing (Env HasOperands)

variable {c : TransferScope} {g : Env} {s : Live} {ids : List Nat}

structure Members (g : Env) (ids : List Nat) (bindings : List (Nat × Nat)) : Prop where
  located : ∀ p ∈ bindings, p.1 ∈ ids ∧ (g.ty p.1).isLoan = false ∧ g.roots p.1 = some (.exact p.2 none)
  covered : ∀ i ∈ ids, (g.ty i).isLoan = false → (g.roots i).isSome → i ∈ bindings.map Prod.fst

private theorem index (h : i ∈ ids) : ∃ ix, (i,ix) ∈ ids.zipIdx := by
  obtain ⟨j,inside,eq⟩ := List.getElem_of_mem h
  exact ⟨j,List.mem_zipIdx_iff_getElem?.mpr (by simp [inside,eq])⟩

theorem Matched.members (h : Matched c g) (layout : g.fields (g.ty src) = some ts)
    (built : nestedPositions c.program c.decl s src parent ids = .ok bindings) : Members g ids bindings := by
  constructor
  · intro p mem
    unfold nestedPositions at built
    dsimp only at built
    split at built
    · cases Except.ok.inj built; contradiction
    split at built <;> try contradiction
    simp only [pure_bind] at built
    obtain ⟨_,_,map⟩ := bind_ok built
    obtain ⟨i,slot,one⟩ := mapM_produced map mem
    obtain ⟨member,condition⟩ := List.mem_filter.mp slot
    have no : (g.ty i).isLoan = false := by simpa [h.typeAt] using (Bool.and_eq_true_iff.mp condition).2
    split at one <;> try contradiction
    rename_i name eq
    obtain ⟨child,read,one⟩ := bind_ok one
    have named := h.exact eq read
    repeat' first
      | cases Except.ok.inj one; exact ⟨member,no,named⟩
      | obtain ⟨_,_,one⟩ := bind_ok one
      | split at one
      | contradiction
  intro i member no named
  obtain ⟨ix,at_⟩ := index member
  obtain ⟨child,hit,_⟩ := h.nested layout built at_ no named
  exact List.mem_map_of_mem hit

private theorem pair_location (h : Matched c g) (built : pairedMembers c.program c.decl src a b ids = .ok bindings)
    (mem : p ∈ bindings) : p.1 ∈ ids ∧ g.roots p.1 = some (.exact p.2 none) := by
  unfold pairedMembers at built
  split at built <;> try contradiction
  obtain ⟨_,_,map⟩ := bind_ok built
  split at map <;> try contradiction
  obtain ⟨⟨ix,parent⟩,_,one⟩ := mapM_produced map mem
  dsimp only at one
  split at one <;> try contradiction
  rename_i i key at_
  obtain ⟨j,read,one⟩ := bind_ok one
  split at one <;> try contradiction
  rename_i eq
  have same := eq_of_beq eq
  cases Except.ok.inj one
  obtain ⟨_,field,next⟩ := Option.bind_eq_some.mp at_
  obtain ⟨_,key,done⟩ := Option.bind_eq_some.mp next
  cases done
  exact ⟨List.mem_of_getElem? field,h.exact key (same ▸ read)⟩

theorem Matched.paired_members (h : Matched c g) (schema : Schema g) (types : HasOperands g (.unpack src ids))
    (built : pairedMembers c.program c.decl src a b ids = .ok bindings) :
    Members g ids bindings ∧ ∀ i ∈ ids, (g.ty i).isLoan = false := by
  have bounds := Bounded.unpack types
  have member_ : ∀ i ∈ ids, (g.ty i).isLoan = false ∧ ((g.roots i).isSome → i ∈ bindings.map Prod.fst) := by
    intro i mem
    obtain ⟨ix,at_⟩ := index mem
    obtain ⟨no,child⟩ := h.pair (s:=#[]) schema bounds.1 (bounds.2 i mem) types.1.2 at_ built
    refine ⟨no,fun named => ?_⟩
    obtain ⟨p,here,_⟩ := child named
    exact List.mem_map_of_mem here
  refine ⟨⟨?_,fun i hit _ => (member_ i hit).2⟩,fun i hit => (member_ i hit).1⟩
  intro pair hit
  obtain ⟨inside,root⟩ := pair_location h built hit
  exact ⟨inside,(member_ _ inside).1,root⟩

end Vive.Core.Check.Flow.Product
