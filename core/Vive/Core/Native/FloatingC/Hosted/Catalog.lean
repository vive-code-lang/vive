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

def related (source target : Catalog) (d : Proc) : Prop :=
  match d.nativeLeaf with
  | some (.external sym) => source sym = target sym
  | _ => True

instance : Decidable (related source target d) := by unfold related; split <;> infer_instance

abbrev Subset (source target : Checked) := External.Every
  (fun (r : Catalog × Catalog) => related r.1 r.2) (catalog source,catalog target) target

theorem available (hit : catalog p sym = some ps) :
    ∃ q ∈ p.procs, q.decl.nativeLeaf = some (.external sym) := by
  obtain ⟨as,bs,e,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem := e.symm ▸ List.mem_append_right as (List.mem_cons_self (a := (sym,ps)) (l := bs))
  obtain ⟨q,m,e⟩ := List.mem_filterMap.mp mem
  split at e <;> try contradiction
  rename_i name leaf
  split at e <;> try contradiction
  cases e
  exact ⟨q,m,leaf⟩

theorem Subset.includes (valid : Subset source target) : Includes (catalog source) target := by
  intro sym ps key
  obtain ⟨q,mem,leaf⟩ := available key
  simpa [related,leaf,key] using valid q mem

def signature? (op : AmbientOp) : Option (List Port × List Port) := do
  if let some instr := instruction? op then return (instr.inputs,[instr.output])
  if let some c := Reference.Ambient.Half.cast? op then return (c.inputs,c.outputs)
  let program ← program? op
  return (program.inputs,program.outputs)

/-- Check the ambient frame independently of external word grants. -/
def NumericShape (d : Proc) : Prop :=
  match d.nativeLeaf with
  | some (.ambient op) => ∀ pair ∈ (signature? op).toList, Ambient.FrameShape d pair.1 pair.2
  | _ => True

instance : Decidable (NumericShape d) := by unfold NumericShape; split <;> infer_instance

def Declared (reg : Catalog) (d : Proc) : Prop :=
  match d.nativeLeaf with
  | some (.external sym) => Direct d ∧ reg sym = some (ports d)
  | _ => NumericShape d

instance : Decidable (Declared reg d) := by unfold Declared; split <;> infer_instance

abbrev Source (p : Checked) := External.Every Declared (catalog p) p

theorem Source.word_registry (h : Source p) (full : Includes registry p) : ScalarC.Hosted.Covers registry p := by
  intro q mem
  have known := h q mem
  unfold External.agrees
  split
  · rename_i sym leaf
    simp only [Declared,leaf] at known
    simp [full _ _ known.2,known.1]
  · rfl

end Vive.Core.Native.FloatingC.Hosted
