-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Captured

/-! Every selected home has the interpreted value of an actual source read. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
def Lands (s : Store α) (reads : List Nat) (rename : Nat → Nat) :=
  ∀ i, rename i = i ∨ ∃ j ∈ reads, s j = s (rename i)

private theorem nonempty_key {v : Value} (h : v.home? = some i) : v ≠ Value.vacant := by
  intro eq; rw [eq] at h; contradiction

theorem source_value (d : Proc) (code : Array Vive.Core.Instr) (calls keep) (nonempty : 0 < code.size)
    (visit : Holds (model d code calls keep) value pc s)
    (mem : (v,j) ∈ (((build d code calls keep).sites[pc]?.map (·.homes)).getD [])) :
    ∃ i ∈ (configuration d code calls keep).effects[pc]!.reads, s i = s j := by
  obtain ⟨current,i,read,origin,slot | canon⟩ := build_provenance d code calls keep pc v j mem
  · exact ⟨i,read,by rw [slot]⟩
  exact ⟨i,read,same visit nonempty (origin.trans current.symm) (origin.symm ▸ nonempty_key canon)⟩

theorem selects (d : Proc) (code : Array Vive.Core.Instr) (calls keep) (nonempty : 0 < code.size)
    (visit : Holds (model d code calls keep) value pc s)
    (picked : Selects key (((build d code calls keep).sites[pc]?.map (·.homes)).getD []) rename) :
    Lands s (configuration d code calls keep).effects[pc]!.reads rename := by
  intro i
  rcases picked i with keep_ | look
  · exact .inl keep_
  obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp look
  right
  apply source_value _ _ _ _ nonempty visit (v:=key i)
  rw [eq]
  exact List.mem_append_right xs List.mem_cons_self

theorem projection (d : Proc) (code : Array Vive.Core.Instr) (calls keep) (pc : Nat) (nonempty : 0 < code.size) :
    let g := build d code calls keep
    ∃ r : ReadMap, r.Typed d.slots.toArray ∧ g.frame[pc]? = code[pc]?.map r.instruction ∧
      ∀ (α : Type) (value : Value → α) (state : Store α), Holds (model d code calls keep) value pc state →
        let reads := (configuration d code calls keep).effects[pc]!.reads
        Lands state reads r.slot ∧ Lands state reads r.word := by
  obtain ⟨r,select,eq⟩ := build_selects d code calls keep pc
  refine ⟨r,select.typed,eq,?_⟩
  intro α value state visit
  exact ⟨selects _ _ _ _ nonempty visit select.slots,selects _ _ _ _ nonempty visit select.words⟩

end ViveProofs.Optimization.Naming.Dynamic
