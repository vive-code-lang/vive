-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Owned.Observed
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Inert

namespace ViveProofs.Scheduling.Lexical.Host.Owned
open Vive.Core Reference

open Vive.Compiler.Correspondence (Catalog)
open Vive.Compiler.Correspondence.Lexical.Owned (External)
open Vive.Compiler.Correspondence.Lexical.Owned.Exact (Failed Faulted InertCallers replies)

/-- Source locations identify the original diagnostic. Suspended
    callers have passed on every owner that could need unwinding. -/
structure Diagnostic (cat : Catalog) (input : Checked) (name : String) extends Caller cat input name where
  sites : Diagnostics.Certificate original
  inert : InertCallers body.source graph

def Caller.diagnose (c : Caller cat input name) : Result (Diagnostic cat input name) := do
  let ⟨sites⟩ ← Diagnostics.check c.original
  if h : InertCallers c.body.source c.graph then return ⟨c,sites,h⟩
  throw "a faulting call has a suspended owning slot"

def diagnose (cat : Catalog) (input : Checked) (name : String) : Result (Diagnostic cat input name) := do
  let c ← read (← Host.prepare input name) cat
  c.diagnose

namespace Diagnostic
variable (c : Diagnostic cat input name)

/-- Follow the lexical request protocol up to the call that
    faults. The provider is interpreted in the source expansion.
    Its message and final memory reach the public caller. -/
def raised (policy : RunPolicy) : Caller.Failure :=
  fun args m msg final =>
    Faulted c.body.source (replies c.body.source.contracts (External c.original.meaning policy Provider.closed))
      (Failed c.original.meaning policy Provider.closed) name args m () msg final ()

def reports (xs : List HostInput) (policy : RunPolicy) (r : RunReport) (bs : Array ByteArray) :=
  c.Returned xs policy r bs ∨ c.Exceptional (c.raised policy) xs r bs

theorem observed_iff :
    (∃ n, runHostObserved input name xs n policy = .ok (r,bs)) ↔ c.reports xs policy r bs := by
  apply c.toCaller.outcomes
  intro args m msg n early
  unfold raised
  rw [external_eq c.original c.left c.right,failed_eq c.original c.left c.right c.sites]
  exact c.body.fault_iff (early.typed c.products c.body.original.typed c.body.original.selected)
    (Provider.closed_supplies _ _) c.inert

end Diagnostic

end ViveProofs.Scheduling.Lexical.Host.Owned
