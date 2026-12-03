-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Inspection

/-!
# Public queries of a selected invocation

The query equivalence includes every direct reply up to a prepared
request, its complete argument vector, current memory and provider
state. The path equivalence also permits descending into retained
workers whose callers remain suspended.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

open FrameOccupancy.Composition (Inputs)
open Paths (Focus Location)
variable {g : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {prog : Program}

def Asks (prog : Program) (supplied : Supply σ) (name : String) (args : Slots) (m : Memory) (h : σ) (calls : List Exchange)
    (target : Target) (actual : Slots) (n : Memory) (k : σ) :=
  Paths.Reads prog supplied (.start name args m h) calls (.request target actual) n k

def Prepared (prog : Program) (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (q : CheckedProc) (args : Slots) (m : Memory) (h : σ) (calls : List Exchange) (target : Target) (actual : Slots)
    (n : Memory) (k : σ) :=
  ∃ raw, Observes g policy oracle q 0 (entrySlots q args) m h raw (.request target actual) n k ∧ prog.history raw = calls

theorem Family.request_iff (family : Family prog g) (ctx : Session g σ) (own : (prog.definition ctx.root).isSome) :
    Asks prog (prog.environment ctx) ctx.root ctx.args ctx.mem ctx.host calls target actual n k ↔
      Prepared prog g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host calls target actual n k := by
  change Paths.Reads _ _ ((Location.initial ctx).expose prog) _ _ _ _ ↔ _
  rw [Paths.observation_iff family (Paths.initial family own)]
  constructor
  · rintro ⟨raw,point,seen,project,at_⟩
    cases point <;> cases at_
    exact ⟨raw,seen,project⟩
  · rintro ⟨raw,seen,project⟩
    exact ⟨raw,_,seen,project,rfl⟩

namespace Certificate
variable (c : Certificate catalog g named root)

theorem request_iff (inputs : Inputs g.records c.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records)) :
    Asks c.source (replies c.source.contracts (External g policy oracle)) root args m h calls target actual n k ↔
      Prepared c.source g policy oracle c.worker args m h calls target actual n k :=
  c.family.request_iff (c.session policy inputs supplied m h) c.included

theorem prefix_iff (inputs : Inputs g.records c.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records)) :
    let ctx := c.session policy inputs supplied m h
    Paths.Reach c.source (replies c.source.contracts (External g policy oracle)) (Focus.start root args m h) events dst point ↔
      Paths.Seen c.source ctx (Location.initial ctx) events dst point :=
  Paths.root_iff c.family (c.session policy inputs supplied m h) c.included

theorem located (inputs : Inputs g.records c.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records))
    (run : Paths.Reach c.source (replies c.source.contracts (External g policy oracle)) (Focus.start root args m h) events dst point) :
    Paths.Located c.source (c.session policy inputs supplied m h) dst point :=
  ((c.prefix_iff inputs supplied).mp run).located c.family (Paths.initial c.family c.included)

end Certificate

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
