-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking
import ViveProofs.Concurrency.Locking.Cells.Progress
import Vive.Core.Reference.Provider.Shared.Model

/-! # Source certificate for workers using a shared descriptor bank

    Local provider transfers establish exact held counts. A root
    returns with every cell released. While it is live, a poll
    can suspend on the particular held cell being acquired.
    The next non-waiting turn has a finite stock-clock bound. -/
namespace ViveProofs.Concurrency.Locking.Cells
open Vive.Core Reference
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Interleaving.Hosted (Driver)
open Provider.Shared (Cell Bank Posting Role Port)

open Provider.Shared (bond)
open FrameOccupancy.Composition (Inputs)
open External (Needs Answer describe)
open Interleaving.Runnable (boot)
open Provider.Shared (Law withBank)
variable {σ : Type} {p : Checked} {c : Plan p name src} {driver : Driver σ} {bank : σ → Bank} {host : σ}

def certify (p : Checked) (name : String) : Result (Plan p name) := do
  let c ← Locking.certify p name
  if ports : covered p then
    if asset : c.worker.method ≠ .regular → Provider.Shared.covered p then
      return ⟨c,ports,asset⟩
    else
      throw "unaccounted descriptor transfer at an external call"
  else
    throw "lock operation lacks a shared descriptor port"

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
      let plan ← certify p name
      return ⟨program,p,deps,loaded,roots,⟨plan⟩⟩

/-- With the provider's bank law, the worker prefix only needs
    the ordinary typed contract on answers actually supplied. -/
theorem Plan.accepts_of_law (law : Law p driver bank)
    (ok : External.Allows (c.worker.environment cfg policy allow (bond bank)) driver (fun r _ val _ => r.valid p val)
      (boot c.worker.root args mem).1 ((boot c.worker.root args mem).2,host) ticks) :
    c.accepts bank driver cfg policy allow args mem host ticks :=
  fun eq prev site val next reply => permission law reply (ok eq prev site val next reply)

theorem replies_of_law (law : Law p driver bank)
    (got : r.reply driver host = .ok (val,next)) (ok : External.Request.valid r p val)
    (wait : val = none → WaitingOn r (bank host)) :
    Replies p driver bank r host :=
  ⟨val,next,got,permission law got ok,wait⟩

/-- The reference driver performs the descriptor transfer itself. -/
theorem Plan.withBank {raw : Driver σ} {start : σ × Bank}
    (ok : External.Allows (c.worker.environment cfg policy allow (bond Prod.snd)) (Provider.Shared.withBank raw)
      (fun r _ val _ => r.valid p val) (boot c.worker.root args mem).1 ((boot c.worker.root args mem).2,start) ticks) :
    c.accepts Prod.snd (Provider.Shared.withBank raw) cfg policy allow args mem start ticks :=
  Plan.accepts_of_law (Provider.Shared.law raw) ok

end ViveProofs.Concurrency.Locking.Cells
