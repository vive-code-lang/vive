-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Fields

/-! A field of an unanchored value has no declared loan. The
    declaration check resolves paired roles on the generic header;
    formation of type arguments preserves them at every opening. -/
namespace Vive.Core.Check.Flow.Product

open Typing (Env HasOperands PairRoles)

variable {g : Env} {ids : List Nat} {r : Record}

/-- A field opened from a carrier without a named position has no
    declared parent of its own. -/
def DirectFields (g : Env) (src : Nat) (fields : List Nat) :=
  g.roots src = none → ∀ i ∈ fields, g.roots i = none

private theorem Schema.unnamed (schema : Schema g) (bound : i < g.slots.size)
    (empty : g.roots i = none) : ¬((g.ty i).scopedRoots? g.records).isSome := by
  have match_ := (schema.signature.declared bound).2
  have none_ : (g.slot i).origins = none := by simpa [Env.roots,Typing.origins] using empty
  intro some_
  have pos := match_.position some_
  simp [Slot.exactRoot?,Slot.productRoots?,none_] at pos

private theorem Schema.unpositioned (schema : Schema g) (roles : PairRoles g.records) (bound : src < g.slots.size)
    (kind : g.ty src = .named n args) (found : g.record n = some r) (bare : g.roots src = none) :
    ∀ f ∈ r.fields, ∀ i < g.slots.size, f.ty.subst (r.params.zip args) = g.ty i → g.roots i = none := by
  have listed := (findDecl?_member found).1
  have flags := schema.anchors _ listed
  have nominal := schema.nominal _ listed
  obtain ⟨host,bind_⟩ := named_slot schema bound kind found
  have plain := schema.unnamed bound bare
  rw [kind,Typing.namedRoots found,not_or] at plain
  have no : r.anchor = none := by simpa using plain.1
  have pair : r.pairedFields = none := by
    cases eq : r.pairedFields <;> try rfl
    exact (plain.2 (roles.instantiated listed nominal schema.anchors bind_ (by simp [eq]))).elim
  intro f mem i inside same
  cases origin : g.roots i <;> try rfl
  obtain ⟨loan,pos⟩ := nominal.positions flags host no bind_ mem
  rw [same] at loan pos
  have owner := pos (schema.scoped inside (by simp [origin]) loan)
  simp [Typing.pairedRole,pair] at owner

theorem Schema.direct_case (schema : Schema g) (roles : PairRoles g.records)
    (types : HasOperands g (.caseOf src tag ids false)) : DirectFields g src ids := by
  have bound := Bounded.caseOf types
  obtain ⟨_,_,_,kind,found,_,each⟩ := case_fields types.1.2
  intro empty i hit
  obtain ⟨f,stored,eq⟩ := each i hit
  exact schema.unpositioned roles bound.1 kind found empty f stored i (bound.2 i hit) eq

theorem Schema.direct_unpack (schema : Schema g) (roles : PairRoles g.records)
    (types : HasOperands g (.unpack src ids)) : DirectFields g src ids := by
  have bound := Bounded.unpack types
  intro empty i hit
  have payload := types.1.2
  have inside := bound.2 i hit
  have mem := List.mem_map_of_mem (f:=g.ty) hit
  cases kind : g.ty src <;> rw [kind] at payload <;> try contradiction
  case named n args =>
    obtain ⟨r,found,rest⟩ := Option.bind_eq_some.mp payload
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp rest
    rw [←Option.some.inj eq] at mem
    simp only [Record.fieldsAt,List.map_map,Function.comp_def,List.mem_map] at mem
    obtain ⟨f,member,eq⟩ := mem
    exact schema.unpositioned roles bound.1 kind found empty f member i inside eq
  case array n t =>
    rw [←Option.some.inj payload] at mem
    have eq : g.ty i = t := List.eq_of_mem_replicate mem
    have slot := (schema.signature.declared bound.1).1
    rw [kind] at slot
    cases slot
    rename_i formed
    cases origin : g.roots i <;> try rfl
    have pos := schema.scoped inside (by simp [origin]) (by rw [eq]; exact formed.noLoan)
    rw [eq,formed.unscoped] at pos
    contradiction

end Vive.Core.Check.Flow.Product
