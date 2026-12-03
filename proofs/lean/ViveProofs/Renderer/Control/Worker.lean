-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Control.Public

/-! For an isolated worker, projection also preserves the exact
    current store and the corresponding label at each budget. -/
namespace ViveProofs.Renderer.Control
open Vive.C.Scalar Vive.C.Scalar.Control

def status (w : Worker) : Status → Status
  | .running cur => .running ((mapping w).exit cur)
  | s => s

private theorem workerStep (w : Worker) (cur : Exit) :
    (normalized w).step addr ((mapping w).exit cur) ops = status w (w.step addr cur ops) := by
  simp only [Worker.step,pc,store,lookup]
  cases w.fetch cur.label with
  | none => rfl
  | some b =>
    cases b with
    | ret | call => rfl
    | transfer f =>
      simp only [Option.map,Layout.block,body]
      cases f.exec addr cur.store ops <;> rfl

theorem worker (w : Worker) (cur : Exit) :
    (normalized w).run addr n ((mapping w).exit cur) ops = status w (w.run addr n cur ops) := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih =>
    simp only [Worker.run,workerStep]
    cases w.step addr cur ops with
    | returned | undefined => rfl
    | running state => exact ih state

theorem read (text : String) (ops : Helpers) :
    Preserved (runWorker text addr n s ops) (runWorker text addr n s ops Parser.parsePhysical) := by
  simp only [runWorker,parse]
  cases Parser.parsePhysical text with
  | none => exact .undefined
  | some w =>
    have init : (⟨(normalized w).entry,s⟩ : Exit) = (mapping w).exit ⟨w.entry,s⟩ := by simp [Layout.exit]
    simp only [Option.map,init,worker]
    cases w.run addr n ⟨w.entry,s⟩ ops <;> constructor

end ViveProofs.Renderer.Control
