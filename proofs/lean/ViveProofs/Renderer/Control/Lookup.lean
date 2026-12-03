-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Definitions
import ViveProofs.Renderer.Control.Fragments

/-! Lookup in the complete unit selects the same C definition before
    and after projection. The function symbol and cells are preserved. -/
namespace ViveProofs.Renderer.Control
open Vive.C.Scalar Vive.C.Scalar.Control

@[simp] theorem name (w : Worker) : (normalized w).name = w.name := (valid w).name.symm
@[simp] theorem params (w : Worker) : (normalized w).params = w.params := (valid w).params.symm
@[simp] theorem locations (w : Worker) : (normalized w).address = w.address := address (valid w)
@[simp] theorem cells (w : Worker) : (normalized w).storage xs = w.storage xs := storage (valid w)
@[simp] theorem entrance (w : Worker) : (normalized w).entry = (mapping w).name w.entry := (valid w).entry

theorem lookup (w : Worker) (pc) :
    (normalized w).fetch ((mapping w).name pc) = (w.fetch pc).map (mapping w).block := (valid w).fetch pc

theorem parse (text : String) : Parser.parseWorker text = (Parser.parsePhysical text).map normalized := rfl

theorem resolved (texts : List String) (symbol : String) :
    Worker.resolve texts symbol = (Worker.physical texts symbol).map normalized := by
  change Worker.resolveWith Parser.parseWorker texts symbol = (Worker.resolveWith Parser.parsePhysical texts symbol).map _
  induction texts with
  | nil => rfl
  | cons text xs ih =>
    rw [Worker.resolveWith_cons,Worker.resolveWith_cons,parse,ih]
    cases Parser.parsePhysical text with
    | none => rfl
    | some w => by_cases same : w.name = symbol <;> simp [Option.filter,same,beq_eq_false_iff_ne]

end ViveProofs.Renderer.Control
