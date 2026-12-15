-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Descriptor
import ViveProofs.Inputs.Word
import Vive.Core.Check.Names

/-! The masks computed by the word and descriptor analyses correspond
    to greatest sets of permissions on the checked instructions. The
    word solver meets the ordinary per-formal checks on distinct workers. -/
namespace ViveProofs.Inputs
open Vive.Core
open FormalPlan (solve)

theorem Kind.offers (k : Kind) : Offers (k.rules q) p i ↔ k.accepts q p i := by
  cases k with
  | descriptor => exact Descriptor.offers q
  | word => exact Word.offers q

theorem Kind.source (k : Kind) : RuleOf (k.table g) e vs ↔ ∃ q ∈ g.procs, q.decl.name = e.1 ∧ (e.2,vs) ∈ k.rules q := by
  constructor
  · rintro ⟨_,decl,slot⟩
    obtain ⟨q,m,eq⟩ := List.mem_map.mp decl
    obtain ⟨name,rfl⟩ := Prod.mk.inj eq
    exact ⟨q,m,name,slot⟩
  · rintro ⟨q,m,name,row⟩
    exact ⟨_,List.mem_map.mpr ⟨q,m,Prod.ext name rfl⟩,row⟩

theorem Kind.provided (k : Kind) : Provides (k.table g) p j ↔ k.provides g p j := by
  constructor
  · rintro ⟨vs,r,all⟩
    obtain ⟨q,m,eq,slot⟩ := (k.source).mp r
    exact ⟨q,m,eq,k.offers.mp ⟨vs,slot,all⟩⟩
  · rintro ⟨q,m,eq,h⟩
    obtain ⟨vs,r,all⟩ := k.offers.mpr h
    exact ⟨vs,k.source.mpr ⟨q,m,eq,r⟩,all⟩

theorem Kind.solution (k : Kind) : Possible (k.table g) = k.allow g := by
  funext j
  simp only [Possible,Kind.allow,Justifies,Kind.provided,Kind.closed]

theorem Kind.allowed (k : Kind) : k.allow g j ↔ k.provides g (k.allow g) j := by
  rw [←k.solution,possible_iff,k.provided]

theorem descriptor (h : Distinct g) : i ∈ (ByteInputs.index (ByteInputs.build g)).getD n [] ↔
    Kind.descriptor.allow g (n,i) := by
  rw [←Kind.solution]
  exact mask_iff (h.names (k := .descriptor))

theorem Distinct.find (h : Distinct g) : g.findProc? n = some q ↔ q ∈ g.procs ∧ q.decl.name = n := by
  constructor
  · rw [Checked.findProc?_eq]
    intro e
    exact ⟨List.mem_of_find?_eq_some e,eq_of_beq (List.find?_some (p := fun r : CheckedProc => r.decl.name == n) e)⟩
  · rintro ⟨m,rfl⟩
    exact findDecl?_named h m

theorem permits_iff (ins : Instr) (xs) :
    ScalarInputs.permits d xs i ins ↔ Kind.word.permits d (· ∈ xs) i ins := by
  simpa only [ScalarInputs.permits,List.contains_iff_mem] using Word.permitsWith_iff ins xs.contains

theorem verified (h : Distinct g) : ScalarInputs.buildPlan g = solve (Kind.word.table g) := by
  have names := (Vive.allDistinct_iff _).mpr h
  simp [ScalarInputs.buildPlan,names,Kind.table,Kind.rules]

theorem word (h : Distinct g) : i ∈ (FormalPlan.index (ScalarInputs.buildPlan g)).getD n [] ↔
    Kind.word.allow g (n,i) := by
  rw [verified h,←Kind.solution]
  exact mask_iff h.names

end ViveProofs.Inputs
