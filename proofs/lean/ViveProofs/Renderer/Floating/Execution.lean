-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Entry
import ViveProofs.Arithmetic.Floating.Sequence

/-!
# Execution of corresponding floating instruction sequences

At each validated C label the current frame supplies the operands
for the corresponding Core instruction. The target primitive picks
its value under the chosen contract. The proof propagates that
stored value and the matching physical layout to the next label,
including through an aliased destination.

`chain_run` composes all blocks through a return. A refused raw
import takes its checked alternate exit with the pre-step store.
The same instruction count suffices in the source and C models.
-/

namespace ViveProofs.Renderer.Floating

open Vive.Core Native
open Vive.C.Floating (Worker)
open Vive.C.Scalar (Store)
open Arithmetic.Floating (Prediction)
open Arithmetic.Floating.Sequence (Evaluation Path)
open Reference.FrameOccupancy.Composition (Matches)
open Native.FloatingC.Workers (Chain)

variable {w : Worker} {store : Store}

private theorem done (site : w.fetch label = some (.ret ok)) :
    w.run host addr (n + 1) ⟨label, store⟩ = .returned ok store := by
  simp only [Vive.C.Floating.Worker.run, Vive.C.Floating.Worker.step, site]

private theorem step (site : w.fetch label = some (.transfer block))
    (result : block.exec host addr store = some out) :
    w.run host addr (n + 1) ⟨label, store⟩ = w.run host addr n out := by
  simp only [Vive.C.Floating.Worker.run, Vive.C.Floating.Worker.step, site, result]

/-- The actual C chain terminates with the effect of a source
    evaluation in the supplied profile. The resulting frame and
    native store correspond at each initialized output. -/
theorem chain_run (model : Contract host choose) (target : Chain w label code)
    (path : Path q rs pc row code) (seen : Matches rs args row slots) (objects : Objects w addr store slots) :
    ∃ ok out final, Evaluation choose code slots ok out ∧ Objects w addr final out ∧
      ∀ extra, w.run host addr (extra + code.length + 1) ⟨label, store⟩ = .returned ok final := by
  induction target generalizing pc row slots store with
  | done site => exact ⟨true, slots, store, .done, objects, fun _ => done site⟩
  | next site target typed matched refused _ ih =>
    cases path with
    | step _ fp ready bound _ next =>
      obtain ⟨_, ran⟩ := seen.scalarResult ready
      obtain ⟨_, input, _⟩ := (Arithmetic.Floating.scalarResult_iff fp).mp ran
      obtain ⟨v, picked, result⟩ :=
        matched_exec matched model (objects.values.inputs input) (objects.ready target typed)
      have allow := model.allows picked
      cases v with
      | none =>
        have reject := refused (Arithmetic.Floating.Sequence.refused input allow)
        refine ⟨false, slots, store, .refuse input picked, objects, fun extra => ?_⟩
        rw [step site result]
        exact done reject
      | some val =>
        obtain ⟨fact, n, rep, ty⟩ := produced (rs := rs) (row := row) (args := args) input allow
        have same := Option.some.inj (typed.symm.trans ty)
        have after := objects.install target (seen.size ▸ bound) same rep
        obtain ⟨ok, out, final, ev, holds, run⟩ := ih next (seen.put _ fact) after
        refine ⟨ok, out, final, .next input picked ev, holds, fun extra => ?_⟩
        rw [step site result, Option.some.inj (matched.1.symm.trans (home target))]
        exact run extra

end ViveProofs.Renderer.Floating
