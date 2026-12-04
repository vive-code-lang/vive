-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.Expected

/-! The returned expression records its own sites and
    a stored value under the enclosing result contract.
    A control transfer contributes no typed sites. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open scoped Persistence

theorem returns (form : Term plan.allowed e) : One plan env (.ret site (some e)) := by
  intro q lead y z ctx e_ run σ m
  obtain ⟨u,d,_,eq,action⟩ := Blocks.returned e site lead ctx.context.ready ctx.result
  unfold Parser.Reads at run
  rw [action] at run
  obtain ⟨_,_,read,last⟩ := (reads_bind ..).mp run
  unfold returning at last
  obtain ⟨_,_,save_,final⟩ := (reads_bind ..).mp last
  have model := rewind save_ (rewind final m)
  obtain ⟨_,_,s,w⟩ := expected form (ctx.context.after (Conversions.erased d)) (ctx.after (Conversions.erased d)).result read model
  rw [table_eq d.same.signatures,d.same.result] at s
  exact ⟨_,.result s,((compressed eq σ).enter w).then ((stored save_ σ).leave (quiet final σ))⟩

theorem transfer : One plan env (.transfer t) := by
  intro q lead y z _ _ ok σ _
  have op : Silent (Blocks.action (.transfer t) lead) := by unfold Blocks.action Elaboration.statement; silence
  exact ⟨_,.transfer,op.success ok σ⟩

end ViveProofs.Inference.Bodies.Occurrences.Statements
