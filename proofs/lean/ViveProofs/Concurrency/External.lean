-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.Plan
import ViveProofs.Concurrency.External.Diagnostics
import Vive.Compiler.Inspect
import Vive.Compiler.Load

/-! # Local progress at foreign calls from a source entry

    The reader follows the compiler's source and root preparation.
    Starting with admitted inputs, every selector reaches a local
    transition or a typed request. The response requirements refer
    to the calls issued along that particular schedule. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

variable {σ : Type} {p : Checked} {name : String}

def Plan.environment (plan : Plan p name) (cfg : RunOptions) (policy : RunPolicy)
    (allow : Admission) (bond : σ → Credit) :=
  session p plan.names plan.method cfg policy allow bond

/-- These laws hold for an arbitrary driver. Each history ends with
    a valid next turn for every priority. A compliant driver can
    return an error, attributed to its first failed request. -/
structure Guarantee (e : Session σ) (d : Driver σ) (t : Task) (s : State σ) (ticks : List Nat) : Prop where
  next : ∀ {u z}, History e d t s ticks u z → ∀ i, Next e i u z
  complete : Supplied e d t s ticks ↔ ∃ u z, History e d t s ticks u z
  failure : Compliant e d t s ticks → ∀ msg, e.run d t s ticks = .error msg ↔ Failed e d t s ticks msg
  cause : ∀ {msg}, e.run d t s ticks = .error msg → Failed e d t s ticks msg ∨ Broken e d t s ticks

theorem Valid.guarantee (v : Valid e t s) : Guarantee e d t s ticks :=
  ⟨fun h => (h.valid v).next, v.supplied_iff, fun clean _ => v.error_iff clean, v.error⟩

theorem Plan.progress (plan : Plan p name) (bond : σ → Credit) (host : σ)
    (needs : Needs plan.method p plan.root args mem (bond host)) (cfg policy allow)
    (d : Driver σ) (ticks : List Nat) :
    let (t,s) := initial plan.root args mem host
    Guarantee (plan.environment cfg policy allow bond) d t s ticks :=
  (plan.starts bond host args mem needs cfg policy allow).guarantee

def Verified (files : Vive.Source.Files) (name : String) :=
  ∃ program p deps, Vive.Compiler.fromFiles files = .ok program ∧
    program.prepareRoots name = .ok (p,deps) ∧ Nonempty (Plan p name)

def certifyFiles (files : Vive.Source.Files) (name : String) : Result (PLift (Verified files name)) :=
  match loaded : Vive.Compiler.fromFiles files with
  | .error why => .error why
  | .ok program =>
    match roots : program.prepareRoots name with
    | .error why => .error why
    | .ok (p,deps) => do
      let plan ← certify (Vive.Compiler.Inspect.declarations p) p name
      return ⟨program,p,deps,loaded,roots,⟨plan⟩⟩

end ViveProofs.Concurrency.External
