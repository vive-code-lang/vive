-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Inventory
import ViveProofs.Optimization.Naming.Heads
import ViveProofs.Optimization.Naming.Latest
import ViveProofs.Optimization.Naming.Shortcut
import Vive.Core.SSA.Derivation

/-! Recover the uncompressed instruction path and its last definition from the indexed lookup. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
/-- Every step in a straight-line segment forwards this slot. -/
def Passage (cfg : CFG) (i first pc : Nat) :=
  first ≤ pc ∧ ∀ k, first ≤ k → k < pc →
    cfg.predecessors[k+1]! = [.from k .success] ∧ Keeps i cfg.effects[k]!.success

def Located (cfg : CFG) (pc i : Nat) : Option (Nat × Definition) → Prop
  | none => Passage cfg i cfg.heads[pc]! pc
  | some (k,v) =>
    (i,v) ∈ cfg.effects[k]!.success ∧ cfg.predecessors[k+1]! = [.from k .success] ∧ Passage cfg i (k+1) pc

structure Indexed (cfg : CFG) : Prop where
  fixed : cfg.fixedInputs = unchangedInputs cfg.entry cfg.effects
  previous : ∀ pc < cfg.heads.size, ∀ i < cfg.entry.size, Located cfg pc i (cfg.previous pc i)
  shortcut : ∀ pc < cfg.heads.size, ∀ e, cfg.predecessors[pc]! = [e] → Direct cfg.predecessors cfg.effects pc cfg.sharedIncoming[pc]!

theorem located (entry : Array Bool) (code : Array Vive.Core.Instr) (preds effects) (hi : i < entry.size) (hl : pc < code.size) :
    let cfg := CFG.index entry code effects preds
    Located cfg pc i (cfg.previous pc i) := by
  let cfg := CFG.index entry code effects preds
  let head := cfg.heads[pc]!
  have part : Segment code preds head pc := (heads entry code preds effects).2 pc hl
  have path (k) (lo : head ≤ k) (lt : k < pc) : cfg.predecessors[k+1]! = [.from k .success] :=
    (inline_before (part.2 k lo lt)).2
  have writes (k) (lo : head ≤ k) (lt : k < pc) (d) (src : (i,d) ∈ cfg.effects[k]!.success) :
      (k,d) ∈ cfg.writes[i]!.toList :=
    (column_iff entry code preds effects hi).mpr ⟨by omega,part.2 k lo lt,src⟩
  change Located cfg pc i (if head != pc then cfg.localWrite? head pc i else none)
  by_cases same : head = pc
  · simp only [same,bne_self_eq_false,Bool.false_eq_true,if_false]
    change Passage cfg i head pc
    rw [same]
    exact ⟨by omega,by omega⟩
  simp only [bne_iff_ne,if_pos same]
  have cert : Last cfg.writes[i]!.toList head pc (cfg.localWrite? head pc i) := last_write entry code preds effects hi
  cases found : cfg.localWrite? head pc i <;> rw [found] at cert
  · refine ⟨part.1,fun k lo lt => ⟨path k lo lt,?_⟩⟩
    exact fun d mem => cert _ _ (writes _ lo lt _ mem) lo lt
  rename_i r
  obtain ⟨k,v⟩ := r
  obtain ⟨mem,lo,lt,last_⟩ := cert
  have from_ := (column_iff entry code preds effects hi).mp mem
  refine ⟨from_.2.2,path k lo lt,by omega,?_⟩
  intro j lower upper
  refine ⟨path j (by omega) upper,?_⟩
  intro d mem
  have := last_ j d (writes j (by omega) upper d mem) upper
  omega

theorem layout (entry : Array Bool) (code : Array Vive.Core.Instr) (preds effects) :
    Indexed (CFG.index entry code effects preds) := by
  have size := (heads entry code preds effects).1
  refine ⟨rfl,?_,?_⟩
  · intro pc bound i hi
    exact located entry code preds effects hi (size ▸ bound)
  intro pc bound e only_
  exact direct entry code effects preds (size ▸ bound) only_

theorem configuration_indexed (d : Proc) (code : Array Vive.Core.Instr) (calls keep) :
    Indexed (configuration d code calls keep) := layout _ _ _ _

end ViveProofs.Optimization.Naming
