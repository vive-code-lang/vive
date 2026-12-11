-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Normalize
import ViveProofs.Optimization.Naming.Dynamic.Ordinary
import ViveProofs.Optimization.Naming.Dynamic.Join
import Vive.Core.SSA.Allocation

/-! The final physical read maps preserve every interpreted named cell on each graph visit. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
def edges (cfg : CFG) : Routes cfg where
  enters pc e := pc < cfg.heads.size ∧ e ∈ cfg.predecessors[pc]!
  bound := And.left
  listed := And.right

noncomputable def model (d : Proc) (code : Array Vive.Core.Instr) (calls keep) :=
  ranked (edges (configuration d code calls keep)) (writes d code calls keep)

theorem assignment {path : Routes cfg} (layout : Layout cfg) (raw : Origins cfg values)
    (hit : valueIn cfg.fixedInputs values[pc]! i = some key) : Names path pc i key := by
  unfold valueIn at hit
  split at hit
  · rename_i fix
    cases Option.some.inj hit
    apply Symbol.fixed
    cases h : cfg.fixedInputs[i]? <;> simp_all [getElem!_def]
  exact renamed layout raw hit

theorem binding {path : Routes (configuration d code calls keep)} (active : 0 < code.size)
    (hit : (build d code calls keep).key pc i ≠ .vacant) :
    Names path pc i ((build d code calls keep).key pc i) := by
  let g := build d code calls keep
  let cfg := configuration d code calls keep
  have fix : g.fixedInputs = cfg.fixedInputs := build_fixed _ _ _ _ active
  change (valueIn g.fixedInputs g.values[pc]! i).getD .vacant ≠ .vacant at hit
  change Names path pc i ((valueIn g.fixedInputs g.values[pc]! i).getD .vacant)
  cases v : valueIn g.fixedInputs g.values[pc]! i
  · rw [v] at hit
    contradiction
  rw [fix] at v
  exact assignment (constructed _ _ _ _) (build_origins _ _ _ _) v

theorem same (visit : Holds (model d code calls keep) value pc s) (nonempty : 0 < code.size)
    (eq : (build d code calls keep).key pc i = (build d code calls keep).key pc j)
    (key : (build d code calls keep).key pc i ≠ .vacant) : s i = s j := by
  have a := binding (path:=edges (configuration d code calls keep)) nonempty key
  rw [eq] at a key
  exact visit.same a (binding nonempty key)

def Retains (value : Store α) (key : Nat → Value) (rename : Nat → Nat) :=
  ∀ i, key i ≠ .vacant → value (rename i) = value i

/-- One physical read map works for every interpretation of the source
    definitions and every reached state. It preserves the value associated
    with each named register and each named slot in that state. -/
theorem allocation (d : Proc) (code : Array Vive.Core.Instr) (calls keep) (pc : Nat) (nonempty : 0 < code.size) :
    let g := build d code calls keep
    ∃ r : ReadMap, r.Typed d.slots.toArray ∧ g.frame[pc]? = code[pc]?.map r.instruction ∧
      ∀ (α : Type) (value : Value → α) (state : Store α), Holds (model d code calls keep) value pc state →
        Retains state (g.key pc) r.slot ∧ Retains state (g.key pc) r.word := by
  obtain ⟨r,select,eq⟩ := build_selects d code calls keep pc
  refine ⟨r,select.typed,eq,?_⟩
  intro α value state visit
  exact ⟨fun i key => (same visit nonempty (select.slots.key_eq select.assigned i).symm key).symm,
    fun i key => (same visit nonempty (select.words.key_eq select.assigned i).symm key).symm⟩

end ViveProofs.Optimization.Naming.Dynamic
