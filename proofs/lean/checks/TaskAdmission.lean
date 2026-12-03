-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Scheduling.Admission

/-! Construct the exact worker-schedule bound for a scalar group
    and a mutable partition from the original files. Each probe
    runs one schedule per candidate admission pattern. -/
open Vive.Core Reference Interleaving
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open ViveProofs.Scheduling.Admission

private def policy : RunPolicy := {admitParallel := true}

private def memory : Memory := {regions := #[⟨#[0,0,0,0,0]⟩]}

private def Guarantee (files : Vive.Source.Files) (xs : Actuals) (n : Nat) :=
  ∃ c : Files files "run", ∀ (ticks : List Nat), n ≤ ticks.length ↔
    ∀ vote, Stops (c.run Hosted.closed {} policy () xs memory vote ticks)

private instance : Decidable (aligned q xs) := by unfold aligned; infer_instance

private def prove (files : Vive.Source.Files) (args : Actuals) : Result {n // Guarantee files args n} := do
  let c ← certifyFiles files "run"
  if a : aligned c.worker args ∧ c.unrestricted then
    match h : c.horizon {} policy args memory (List.range 300) with
    | some n => return ⟨n,c,c.measured a.1 (c.any_memory (mem := memory) a.2) h⟩
    | none => throw "incomplete schedule probe"
  throw "unexpected worker signature"

run_cmd
  let samples : List (String × Actuals) := [
    ("source",[.word 1,.word 2,.word 3,.word 4]),
    ("partition",[.view (.bytes ⟨0,0,5⟩),.word 2,.word 4])]
  for (name,args) in samples do
    let files ← Vive.Source.load ("../../surface/tests/concurrency/scopes/" ++ name ++ ".vive")
    let n ← IO.ofExcept (prove files args)
    Lean.logInfo m!"{name} has an exact threshold of {n.val} turns over all admissions and schedules."
