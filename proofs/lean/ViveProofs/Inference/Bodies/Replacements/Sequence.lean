-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.State

/-! The assignment extension and its source interpretation
    compose along the lexical statement order. Terminators
    finish the current list with the same terminal flag. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot)
open Discovery (next)
open Traversal (sequence)

private theorem one {q : Snapshot old} (st i) : (sequence (next i) [st] q).2 = (next i st q).2 := rfl

theorem list {q : Snapshot old} (forms : ∀ s ∈ xs, Step plan s) (ctx : Entry plan q σ w c i)
    (typed : Conversions.Scripts.Block plan.target c w xs stop v ks ds) :
    let z := (sequence (next i) xs q).2
    Trace plan q z σ v (BlockLaw plan q z w v c i xs stop) := by
  induction xs generalizing q σ w ks ds with
  | nil => cases typed; exact Trace.refl ctx.toStart (fun _ _ => ⟨_,_,.empty⟩)
  | cons a xs ih =>
    cases typed with
    | done s =>
      have first := forms _ (.head _) ctx s
      rw [one]
      exact first.congr fun _ ⟨_,_,step⟩ => ⟨_,_,.done step⟩
    | next step tail =>
      have first := forms _ (.head _) ctx step
      obtain ⟨_,move,after⟩ := first.build
      have rest := ih (fun s m => forms s (.tail _ m)) (ctx.next first.progress move after) tail
      exact (first.then move rest).congr fun _ ⟨⟨_,_,a⟩,⟨_,_,b⟩⟩ => ⟨_,_,.next a b⟩

theorem block {xs : Array Stmt} (forms : ∀ s ∈ xs, Step plan s) : Block plan xs := by
  intro _ _ _ _ _ _ _ _ _ _ ctx typed
  rw [Discovery.scan_sequence]
  exact list (fun s mem => forms s (Array.mem_toList.mp mem)) ctx typed

end ViveProofs.Inference.Bodies.Replacements
