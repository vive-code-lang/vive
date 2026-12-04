-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Columns

/-! Each indexed head begins a chain of singleton success predecessors. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
def Segment (code : Array Vive.Core.Instr) (preds : Preds) (head pc : Nat) :=
  head ≤ pc ∧ ∀ k, head ≤ k → k < pc → inlineBefore code preds (k+1) = some k

theorem Segment.empty (pc : Nat) : Segment code preds pc pc := ⟨by omega,by omega⟩

theorem Segment.push (seg : Segment code preds head prev) (next : inlineBefore code preds pc = some prev) :
    Segment code preds head pc := by
  have eq := (inline_before next).1
  refine ⟨by have := seg.1; omega,?_⟩
  intro k lo hi
  by_cases lt : k < prev
  · exact seg.2 k lo lt
  have last : k = prev := by omega
  rwa [last,eq]

def Segments (code : Array Vive.Core.Instr) (preds : Preds) (heads : Array Nat) :=
  heads.size = code.size ∧ ∀ pc < code.size, Segment code preds heads[pc]! pc

theorem initial_segments (code : Array Vive.Core.Instr) : Segments code preds (init code.size width).1 := by
  refine ⟨by simp [init],?_⟩
  intro pc hi
  simp [init,getElem!_def,hi,Segment.empty]

theorem grow_segments {s : Group} (segs : Segments code preds s.1) (hi : pc < code.size) :
    Segments code preds (grow code preds effects s pc).1 := by
  unfold grow
  split
  · exact segs
  rename_i prev prior
  have inc := (inline_before prior).1
  refine ⟨by simpa using segs.1,?_⟩
  intro k hk
  by_cases same : pc = k
  · subst k
    have inside : pc < s.1.size := segs.1.symm ▸ hi
    simp only [Array.set!_eq_setIfInBounds,getElem!_def,Array.getElem?_setIfInBounds,if_true,inside]
    simpa only [getElem!_def] using (segs.2 prev (by omega)).push prior
  simpa [Array.set!_eq_setIfInBounds,getElem!_def,Array.getElem?_setIfInBounds,same] using segs.2 k hk

theorem heads (entry : Array Bool) (code : Array Vive.Core.Instr) (preds effects) :
    Segments code preds (CFG.index entry code effects preds).heads := by
  have eq := congrArg MProd.fst (index_eq entry code effects preds)
  change (CFG.index entry code effects preds).heads = _ at eq
  rw [eq]
  exact List.foldlRecOn (motive:=fun s : Group => Segments code preds s.fst) _ _
    (initial_segments code) (fun _ segs _ member => grow_segments segs (position_iff.mp member).2)

end ViveProofs.Optimization.Naming
