-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Infer
import ViveProofs.Inference.Bodies.Checking.Infer
import ViveProofs.Surface.Rewrite.Arrays

/-! Reading a program pairs each declaration with its
    inferred row. Every final model interprets all rows
    in the same shared signature environment. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Effects.Generation (Sequence)
open ViveProofs.Surface.Rewrite (Ordered Paired)

def Labels (q : Problem) (ws : List Work) := ∀ w ∈ ws, Named q w

theorem Labels.after (ns : Labels q (w :: ws)) (r : Change q z cs phase) : Labels z ws :=
  fun a h => (ns a (.tail _ h)).after r.same.signatures

theorem sequence (runs : Sequence infer ws q rows z) (ctx : Group.ReadyGroup allowed q) (shape : Checking.Shapes allowed q ws)
    (ns : Labels q ws) : ∀ σ, Model z.store σ → Ordered (Matched q σ) ws rows := by
  induction runs with
  | nil => simp [Ordered]
  | cons run rest ih =>
    obtain ⟨_,step,first⟩ := inferred ctx ((shape _ (.head _)).supported run) (ns _ (.head _)) run
    have next := ih (ctx.after step) (shape.next run) (ns.after step)
    have relation := Checking.collect rest (shape.next run)
    rw [same step.same] at next
    exact fun σ m => Ordered.cons.mpr ⟨first σ (relation.progress.store σ m),next σ m⟩

theorem ordered {ws : Array Work} {rows : Array Inferred}
    (ok : Parser.Reads (ws.mapM infer) q rows z) (ctx : Group.ReadyGroup allowed q)
    (shape : Checking.Shapes allowed q ws.toList) (ns : Labels q ws.toList) (m : Model z.store σ) :
    Paired (Matched q σ) ws rows := by
  simpa using (sequence (Sequence.array ok) ctx shape ns σ m).arrays

end ViveProofs.Inference.Bodies.Occurrences.Rows
