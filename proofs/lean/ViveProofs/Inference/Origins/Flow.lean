-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Bindings
import ViveProofs.Inference.Origins.Scope

/-! Composition of lexical scope changes, including restoration after a nested expression or block. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open scoped ViveProofs.Effects.Generation

theorem sequence {a : Solve α} {next : α → Solve β} (l : Achieves r start mid a)
    (f : ∀ x, Achieves r mid stop (next x)) : Achieves r start stop (a >>= next) := by
  constructor
  intro q x z run good
  obtain ⟨y,_,first,last⟩ := (reads_bind ..).mp run
  exact (f y).success last (l.success first good)

theorem failure (site code msg) : Achieves r start stop (atSite (α := α) site code msg) := by
  constructor
  intro _ _ _ bad
  cases bad

theorem reject {f : α → Solve β} : Achieves r start stop (atSite site code msg >>= f) := by
  constructor
  intro _ _ _ bad
  cases bad

register_simp_attr lexical_origin_steps

scoped macro "origin_step" : tactic => `(tactic|
  first
    | with_reducible apply reject
    | exact fixed rfl rfl
    | (intro)
    | with_reducible apply Relates.bind
    | with_reducible apply Relates.choose
    | with_reducible apply Relates.dependent
    | with_reducible apply Relates.array_fold
    | with_reducible apply Relates.array_for'
    | with_reducible apply Relates.array_for
    | with_reducible apply Relates.list_for
    | with_reducible apply Relates.modify
    | with_reducible apply Relates.discard
    | (simp only [lexical_origin_steps, *]; done)
    | flow_step Relates.bind)

scoped macro "keeps_origins" : tactic => `(tactic| repeat' origin_step)

/-- A nested pass sees the outer declarations on entry and restores
    their visibility on exit, retaining all recorded inner references. -/
theorem enclosed {act : Solve α} (inner : Achieves r start stop act) : Checks r start (nested act) := by
  constructor
  intro q x z run ok
  unfold nested at run
  obtain ⟨_,_,initial,run⟩ := (reads_bind ..).mp run
  cases initial
  obtain ⟨_,_,enter,run⟩ := (reads_bind ..).mp run
  cases enter
  obtain ⟨_,_,body,done⟩ := (reads_bind ..).mp run
  have ready := inner.success body ⟨ok.lookup,ok.sources⟩
  cases done
  exact ⟨ok.lookup,ready.sources⟩

end ViveProofs.Inference.Origins
