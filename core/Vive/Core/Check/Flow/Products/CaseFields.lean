-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Pairs
import Vive.Core.Typing.Positions.Scope

/-! Each nested position in a constructor arm uses the arm’s enclosing
    variant root. Role pairs attach to ordinary records. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

variable {g : Env} {ids : List Nat} {tag dst i : Nat}

private theorem selected (good : g.payload (g.ty dst) tag take false = some (ids.map g.ty)) :
    ∃ n args r, g.ty dst = .named n args ∧ g.record n = some r ∧ r.cases.isEmpty = false ∧
      ∀ i ∈ ids, ∃ f ∈ r.fields, f.ty.subst (r.params.zip args) = g.ty i := by
  cases t : g.ty dst <;> rw [t] at good <;> try contradiction
  rename_i n args
  obtain ⟨r,lookup,chosen⟩ := Option.bind_eq_some.mp good
  obtain ⟨_,ok,fields⟩ := Option.bind_eq_some.mp chosen
  have bound : tag < r.cases.length := by
    simp [guard] at ok
    exact ok.1
  refine ⟨n,args,r,rfl,lookup,?_,fun i member => ?_⟩
  · cases h : r.cases <;> first | rfl | simp [h] at bound
  have mem := List.mem_map_of_mem (f := g.ty) member
  rw [←Option.some.inj fields] at mem
  obtain ⟨⟨a,j⟩,hit,eq⟩ := List.mem_map.mp mem
  have seen := List.mem_map_of_mem (f := Prod.fst) hit
  simp only [Record.caseFields,List.zipIdx_map_fst] at seen
  obtain ⟨raw,member,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.mem_of_mem_take seen))
  exact ⟨raw,member,eq⟩

structure Tagged (g : Env) (w : Nat) (ids : List Nat) : Prop where
  carrier : ∃ n args r, g.ty w = .named n args ∧ g.record n = some r ∧ r.cases.isEmpty = false
  owner : ((g.ty w).scopeRoot? g.records).isSome
  child : ∀ i ∈ ids, (g.ty i).isLoan = false → (g.roots i).isSome → ((g.ty i).scopeRoot? g.records).isSome

theorem Schema.tagged (schema : Schema g) (bound : Bounded g dst ids)
    (good : g.payload (g.ty dst) tag take false = some (ids.map g.ty)) (named : (g.roots dst).isSome) :
    Tagged g dst ids := by
  obtain ⟨n,args,r,ty,read,flags,each_⟩ := selected good
  have mem := List.mem_of_find?_eq_some (show g.records.find? (·.name == n) = some r from by simpa [Env.record,findDecl?] using read)
  obtain ⟨host,subst⟩ := named_slot schema bound.1 ty read
  have pair : r.pairedFields = none := by
    cases eq : r.pairedFields <;> try rfl
    have contradiction_ := (schema.anchors r mem).product (by simp [eq])
    rw [flags] at contradiction_
    contradiction
  have parent := schema.scoped bound.1 named (Typing.payload_owns good)
  rw [ty,Typing.namedRoots read] at parent
  have single : r.anchor.isSome := parent.resolve_right (by simp [Record.pairRoots?,Record.pairIndices?,pair])
  refine ⟨⟨n,args,r,ty,read,flags⟩,by rw [ty,Typing.namedRoot read]; exact single,fun i hit owns origins_ => ?_⟩
  obtain ⟨f,member,eq⟩ := each_ i hit
  have pos := schema.scoped (bound.2 i hit) origins_ owns
  rw [←eq] at pos ⊢
  exact Typing.Nominal.variantSingle schema.nominal schema.anchors mem flags host single member subst pos

theorem Tagged.direct (tagged : Tagged g dst ids) (slot : g.roots i = some (.exact parent none)) :
    Typing.Position g s dst j i (.exact parent none) := by
  obtain ⟨n,args,r,ty,read,flag⟩ := tagged.carrier
  exact ⟨parent,by rw [slot]; rfl,r,by rw [ty]; exact read,parent,rfl,by simp [Typing.directParent,flag]⟩

end Vive.Core.Check.Flow.Product
