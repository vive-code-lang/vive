-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.Terms
import ViveProofs.Inference.Discovery.Replacement.Actions

/-! A write probes its expression against any known
    destination type. This type is already a source anchor.
    Deferring an open destination introduces no new type. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot probe replacement observe)
open Discovery.Replacement (remember read replacement_missing replacement_of)

theorem replacing (h : Probes old p lang e) (n : Token) : Keeps p lang (replacement (old := old) n e) := by
  intro q init
  cases slot : q.locals[n.text]? with
  | none => rw [replacement_missing slot]; exact h none false q init
  | some dst =>
    rw [replacement_of slot]
    let z := (observe dst q).2
    have next : Inside p lang z := Keeps.ask (some dst) q init
    cases ty : (observe dst q).1 with
    | some t =>
      have anchor := init.types.find dst _ _ ty
      exact h _ false _ (Keeps.fixed anchor z next)
    | none =>
      have done_ := h none false z next
      exact ⟨done_.types,done_.language⟩

end ViveProofs.Inference.Bodies.Checking
