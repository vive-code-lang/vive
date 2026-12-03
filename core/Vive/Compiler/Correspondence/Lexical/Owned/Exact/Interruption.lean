-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption.Unwind
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Prefixes

/-!
# Interrupted invocations of a checked program

`Corresponds` gives lexical and serial Reference equivalences for
the entire prefix at an interruption, a supplied fault with its
diagnostic, and a blocked request with its memory and host state.
At a fault, `Unwind` pairs the lexically suspended callers with
the actual physical frames. The same result holds for a private
operation when its family passes the role protocol check.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

open FrameOccupancy.Composition (Inputs)
open Paths (Location Focus)
variable {g : Checked} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

namespace Interruption

def Input (ctx : Session g σ) := Focus.start ctx.root ctx.args ctx.mem ctx.host

def Failed (p : Program) (ctx : Session g σ) :=
  Faults p (p.environment ctx) (SupplyFailure g ctx.policy ctx.oracle) (Input ctx)

def PendingReply (p : Program) (ctx : Session g σ) :=
  Waits p (p.environment ctx) (SupplyFailure g ctx.policy ctx.oracle) (Input ctx)

def Fault (ctx : Session g σ) (why : String) :=
  Provider.Execution g ctx.policy ctx.oracle (Machine.frame ctx.proc ctx.args) [] ctx.mem ctx.host (.fault why)

structure Corresponds (p : Program) (ctx : Session g σ) : Prop where
  origin_iff : ∀ {events origin}, Observed p ctx (Input ctx) events origin ↔ Occurs p ctx (Location.initial ctx) events origin
  fault_iff : ∀ {why k}, Failed p ctx why k ↔ ∃ n, Fault ctx why n k
  unwind_iff : ∀ {why n k}, Fault ctx why n k ↔
    ∃ events origin ks, Unwind p ctx (Location.initial ctx) events origin ks why ∧
      ParallelReturn.unwind ks origin.mem = n ∧ origin.host = k
  blocked_iff : ∀ {n k}, PendingReply p ctx n k ↔ Provider.Stalls g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host n k

end Interruption

theorem Family.interruptions (family : Family p g) (ctx : Session g σ) (own : (p.definition ctx.root).isSome) :
    Interruption.Corresponds p ctx := by
  have live := Paths.initial family own
  exact ⟨Interruption.observed_iff family live,Interruption.faults_iff family live,Interruption.unwind_iff family live,
    (Interruption.waits_iff family live).trans Provider.Interrupted.blocked_iff⟩

theorem Certificate.interruptions (cert : Certificate catalog g named root)
    (inputs : Inputs g.records cert.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records)) :
    Interruption.Corresponds cert.source (cert.session policy inputs supplied m h) :=
  cert.family.interruptions (cert.session policy inputs supplied m h) cert.included

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
