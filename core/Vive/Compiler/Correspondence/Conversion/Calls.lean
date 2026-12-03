-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Terms
import Vive.Core.Instantiation.Callees
import Vive.Core.CallSlots

/-!
# Symbolic slot transfer across numerical procedure calls

The callee receives the symbolic actuals in declaration order and
uninitialized local symbols. Its argument positions move out of the
caller and return in the same order on either exit. The symbolic
transfer uses the same polymorphic gather and restore functions as
the runtime. A pending frame also retains both continuation labels.

The candidate instruction budget for an acyclic call graph sums
the worker's sites and a callee cost per reached call. The complete
path witness records whether that budget suffices.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Core Reference
open IEEE (Precision Raw)
open Lexical (Term Test)

abbrev Lookup := String → Option CheckedProc

structure Pending where
  proc : CheckedProc
  saved : Table
  args : List Nat
  yes : Nat
  no : Nat

def entered (tbl : Table) (child : CheckedProc) (args : List Nat) :=
  CallSlots.gather tbl args ++ Array.replicate child.decl.locals.length none

def parked (proc : CheckedProc) (tbl : Table) (args : List Nat) (yes no : Nat) : Pending :=
  ⟨proc, args.foldl (fun t i => t.set! i none) tbl, args, yes, no⟩

def Pending.target (k : Pending) (ok : Bool) := if ok then k.yes else k.no

def Pending.restored (k : Pending) (tbl : Table) := CallSlots.restore k.saved k.args tbl

private abbrev Costs := Std.HashMap String Nat

private def cost (find : Lookup) : Nat → CheckedProc → Costs → Option (Nat × Costs)
  | 0, _, _ => none
  | n+1, proc, counts => do
    if let some total := counts[proc.decl.name]? then return (total, counts)
    let mut total := proc.code.size
    let mut counts := counts
    for (ins, _) in (← proc.reachable.toOption) do
      if let .step (.call name _ _ _) .. := ins then
        let (child, new) ← cost find n (← find name) counts
        total := total + child
        counts := new
    return (total, counts.insert proc.decl.name total)

/-- Include one callee body cost per reached call site. Repeated
    calls share the cost computation and each contribute its cost. -/
def budget (p : Checked) (q : CheckedProc) := (cost p.findProc? p.procs.length q {}).map Prod.fst

end Vive.Compiler.Correspondence.Conversion
