-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.Fragments
import ViveProofs.Renderer.Shared.Stack

/-! The two models take the same branches at each block. They
    agree on the complete active frame, on undefined executions,
    and on the entire caller store when the root returns. -/
namespace ViveProofs.Renderer.Shared
open Vive.C.Scalar
open Vive.C.Scalar.Shared (Frame)
variable {cur : Exit} {w : Worker} {read : Worker.Resolver}

theorem advances (link : Stack home f cur.store outer saved) :
    Related home (Shared.step read w f cur outer ops) (Program.step texts w (f.project cur) saved ops read) := by
  simp only [Shared.step,Program.step,Frame.project]
  cases w.fetch cur.label with
  | none => exact .undefined
  | some b =>
    cases b with
    | ret flag => exact finish link
    | call site => exact enter link
    | transfer code =>
      dsimp only
      rw [flow link.valid.distinct]
      cases ok : code.exec (f.resolve w.address) cur.store ops with
      | none => exact .undefined
      | some next => exact .running (link.changed (effects link.valid ok))

theorem runs (link : Related home a b) : Related home (Shared.run read n a ops) (Program.run texts n b ops read) := by
  induction n generalizing a b with
  | zero => simpa only [Shared.run,Program.run] using link
  | succ n ih =>
    cases link with
    | returned => exact .returned
    | undefined => exact .undefined
    | running stack => exact ih (advances stack)

theorem starts (found : read sym = some w) (bound : Bounded w.vars.length heap) :
    Related (Frame.root w.vars.length) (Shared.start read sym heap) (Program.start texts sym heap read) := by
  rw [Shared.start,Program.start,found]
  exact initial bound

theorem invokes (found : Worker.resolve texts symbol = some w) (bound : Bounded w.vars.length heap) :
    Related (Frame.root w.vars.length) (Shared.call texts symbol n heap ops) (Program.invoke texts symbol n heap ops) :=
  runs (starts found bound)

theorem Related.same_result (r : Related (B := B) (Frame.root size) x y) :
    x = .returned ok store ↔ y = .returned ok store := by
  cases r <;> simp [Frame.root,Frame.view,Function.comp_def]

theorem Related.same_undefined (r : Related (B := B) home x y) : x = .undefined ↔ y = .undefined := by
  cases r <;> simp

theorem in_unit (bound : Bounded w.vars.length heap) :
    Shared.inUnit texts w fuel heap read = Program.inUnit texts w fuel heap read :=
  (runs (initial bound)).status

theorem worker (w : Worker) (texts : List String) (xs : List Int) (fuel : Nat) (read := Worker.resolve texts) :
    Shared.inUnit texts w fuel (w.storage xs) read = Program.inUnit texts w fuel (w.storage xs) read :=
  in_unit (storage w xs)

end ViveProofs.Renderer.Shared
