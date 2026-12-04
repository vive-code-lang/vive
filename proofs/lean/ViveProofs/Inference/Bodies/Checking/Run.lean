-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.Scan
import ViveProofs.Inference.Bodies.Checking.Queue

/-! Each turn of discovery preserves the source bounds on
    anchors. The bound holds when the queue terminates for
    any declaration set, including inconsistent equations. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Data Snapshot Agenda)
open Discovery (Language)

theorem turn (forms : ReadsForms lang ds) (init : Inside (Ordinary lang.calls.env) lang ctx)
    (todo : work.todo = i::rest) : Inside (Ordinary lang.calls.env) lang (PrivateInputs.advance ds ctx work i rest todo) := by
  let start := Discovery.Watching.start ctx work i rest todo
  have h : Inside (Ordinary lang.calls.env) lang start := ⟨init.types,init.language⟩
  exact finish_scan (visit forms i start h)

theorem run (forms : ReadsForms lang ds) (init : Inside (Ordinary lang.calls.env) lang ctx) (work : Agenda) :
    Within (Ordinary lang.calls.env) (PrivateInputs.run ds ctx work) := by
  induction ctx,work using PrivateInputs.run.induct ds with
  | case1 ctx work empty =>
    rw [Discovery.run_empty empty] 
    exact init.types
  | case2 ctx work i rest todo z ih =>
    rw [Discovery.run_cons todo]
    exact ih (turn forms init todo)

theorem discovery (forms : ReadsForms (Discovery.language (PrivateInputs.context q)) ds)
    (init : Within (Ordinary q.env) q.store.forest) : Within (Ordinary q.env) (PrivateInputs.discover q ds) :=
  run forms (ctx := PrivateInputs.context q) ⟨init,rfl⟩ _

end ViveProofs.Inference.Bodies.Checking
