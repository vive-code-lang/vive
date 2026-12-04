-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Dispatch

/-! An interaction certifies both directions of a single source request.
    Each accepted answer identifies a physical continuation and a
    symbolic state satisfying the output row. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (World activation)
def receipt (q : CheckedProc) (modes : List (Option Row)) (next : Option Row → Node)
    (v : Valuation) (value : Option Packet) (x : World σ) (y : Region.Reference.State σ) :=
  ∃ r ∈ modes, fitsReply r value ∧ ∃ slots,
    (next r).state.Valid (v.next value) slots q.decl.slots.length ∧ y = (next r).site.pack q slots x

structure Interaction (w : Worker) (pc : Nat) (s : State) (key : Request) (ts : Terms) where
  modes : List (Option Row)
  next : Option Row → Node
  issue : ∀ {σ α : Type} {oracle : Provider.Oracle σ} {k : Option Packet → Computation α}
    {meaning p policy calls v slots world post cost} {probe : SmallStep.Probe σ},
    Agreement w.imports p policy oracle calls meaning (Valuation.roots v) probe → s.Valid v slots w.proc.decl.slots.length →
    (∀ {out x y}, receipt w.proc modes next v out x y → Follows (activation p policy oracle calls) meaning (w.imports.Allows (Valuation.roots v)) probe.focus (k out) x y post (cost-1)) →
    Follows (activation p policy oracle calls) meaning (w.imports.Allows (Valuation.roots v)) probe.focus (.ask key (ts.eval v) k)
      world ((Site.here pc).pack w.proc slots world) post cost

end Vive.Compiler.Correspondence.Lexical
