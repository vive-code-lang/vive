-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Hosted.Leaf

/-!
# Source provider declarations across optimizer reconstruction

Records in the word registry of the reconstructed graph occur in
the original registry with identical input and result modes. This
finite check permits the target to omit unreachable declarations. A
checked numerical signature identifies all live inputs, fresh outputs
and their types on each status in the original graph.
-/

namespace Vive.Core.Native.FloatingC.Hosted

open IEEE.Ambient (Port)
open Reference.Ambient (instruction?)
open Reference.Ambient.Formula (program?)
open ScalarC.Hosted (Direct Catalog catalog ports)

def Includes (registry : Catalog) (p : Checked) :=
  ∀ sym ps, catalog p sym = some ps → registry sym = some ps

def related (source target : Checked) (d : Proc) : Prop :=
  match d.nativeLeaf with
  | some (.external sym) => catalog source sym = catalog target sym
  | _ => True

instance : Decidable (related source target d) := by unfold related; split <;> infer_instance

abbrev Subset (source target : Checked) := ∀ q ∈ target.procs, related source target q.decl

theorem available (hit : catalog p sym = some ps) :
    ∃ q ∈ p.procs, q.decl.nativeLeaf = some (.external sym) := by
  apply Classical.byContradiction
  intro miss
  have no : catalog p sym = none := by
    unfold catalog
    apply List.findSome?_eq_none_iff.mpr
    intro q member
    split
    · rename_i n leaf
      split
      · rename_i rel
        have eq := rel.1
        subst n
        exact (miss ⟨q,member,leaf⟩).elim
      · rfl
    · rfl
  cases hit.symm.trans no

theorem Subset.includes (valid : Subset source target) : Includes (catalog source) target := by
  intro sym ps key
  obtain ⟨q,mem,leaf⟩ := available key
  simpa [related,leaf,key] using valid q mem

def signature? (op : AmbientOp) : Option (List Port × List Port) := do
  if let some instr := instruction? op then return (instr.inputs,[instr.output])
  if let some c := Reference.Ambient.Half.cast? op then return (c.inputs,c.outputs)
  let program ← program? op
  return (program.inputs,program.outputs)

def Declared (p : Checked) (d : Proc) : Prop :=
  match d.nativeLeaf with
  | some (.external sym) => Direct d ∧ catalog p sym = some (ports d)
  | some (.ambient op) => ∀ pair ∈ (signature? op).toList, Ambient.FrameShape d pair.1 pair.2
  | _ => True

instance : Decidable (Declared p d) := by unfold Declared; split <;> infer_instance

abbrev Source (p : Checked) := ∀ q ∈ p.procs, Declared p q.decl

theorem Source.word_registry (h : Source p) (full : Includes registry p) : ScalarC.Hosted.Covers registry p := by
  intro q mem
  have known := h q mem
  unfold ScalarC.Hosted.Consistent
  split
  · rename_i sym leaf
    simp only [Declared,leaf] at known
    exact .inr ⟨full _ _ known.2,known.1⟩
  · exact True.intro

end Vive.Core.Native.FloatingC.Hosted
