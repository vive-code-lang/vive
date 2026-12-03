-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Placement

/-!
# Validate each phase in its proposed frame

Public request and result packets enumerate the occupied roles of
their declared signatures. Each operand reads a captured input or
a visible position of an earlier reply. At a loop entry the same
source round is checked with the proposed placements for all visits.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

def prepare (sigs : Contracts) (sig : Signature) (ps : List Placement) (previous : List Projection) :
    Protocol → Protocol
  | .returns ok bs =>
    let values := outputs sig ok bs
    if values.visible ps.length previous then .returns ok (carried ps values.bindings)
    else .unsupported "private output operand"
  | .call target bs next =>
    let values := inputs sigs target bs
    if values.visible ps.length previous then
      .call target (carried ps values.bindings) fun ok => prepare sigs sig ps (previous ++ [responses sigs target]) (next ok)
    else .unsupported "private call operand"
  | .test t next =>
    if available ps.length previous t then .test (relocated ps t) fun ok => prepare sigs sig ps previous (next ok)
    else .unsupported "private condition operand"
  | .enter xs k =>
    if xs.values.all (visible ps.length previous) then
      .enter {xs with values := xs.values.map (relocate ps)} fun layout =>
        prepare sigs sig layout [] (k (homes xs.values.length))
    else .unsupported "private loop capture"
  | .again bs =>
    let xs := nextBindings bs
    if xs.all (visible ps.length previous) then
      match pin ps (xs.map (relocate ps)) with
      | some entries => .again entries
      | none => .unsupported "changed carried layout"
    else .unsupported "private carried operand"
  | .unsupported why => .unsupported why
  | .free => .unsupported "unconstrained source handoff"

def completeRoles (sigs : Contracts) (sig : Signature) := prepare sigs sig (homes sig.width)

private theorem revisit {sigs : Contracts} {sig : Signature} {plan : Protocol} {hold : Protocol}
    (reached : Arrives ⟨s,earlier ++ (calls ++ tail)⟩ bs (prepare sigs sig ps (ranges (responses sigs) earlier) plan) calls)
    (written : Fits ⟨s,earlier ++ (calls ++ tail)⟩ bs t)
    (more : Seeks sigs sig (some hold) ⟨snapshot ps t,[]⟩ hold (tail.map (project (responses sigs))) point) :
    Seeks sigs sig (some hold) (localTape ps s (responses sigs) earlier) plan ((calls ++ tail).map (project (responses sigs))) point := by
  induction plan generalizing earlier calls with
  | free | unsupported => cases reached
  | enter | returns => simp only [prepare] at reached; split at reached <;> cases reached
  | again entries =>
    simp only [prepare] at reached
    split at reached <;> try contradiction
    rename_i ok
    split at reached <;> try contradiction
    rename_i bindings pinned
    cases reached
    apply Seeks.again
    rw [captured ok ⟨_,pinned,written⟩]
    exact more
  | test t next ih =>
    simp only [prepare] at reached
    split at reached <;> try contradiction
    rename_i ok
    cases reached with
    | test pred rest => exact .test ((tested ok).trans pred) (ih _ rest written)
  | call name bs next ih =>
    simp only [prepare] at reached
    split at reached <;> try contradiction
    cases reached with
    | @call _ _ _ _ reply target _ rest =>
      apply Seeks.call (reply := project (responses sigs) reply) target
      have sub := ih reply.ok (earlier := earlier ++ [reply]) (by simpa [ranges,target] using rest)
        (by simpa using written)
      simpa [received,localTape,project] using sub

theorem visits {sigs : Contracts} {sig : Signature} {hold : Protocol}
    (travel : Passages (prepare sigs sig ps [] hold) start calls last tail)
    (more : Seeks sigs sig (some hold) ⟨snapshot ps last,[]⟩ hold (tail.map (project (responses sigs))) point) :
    Seeks sigs sig (some hold) ⟨snapshot ps start,[]⟩ hold (calls.map (project (responses sigs))) point := by
  induction travel with
  | nil => exact more
  | cons reached written _ ih =>
    exact revisit (earlier := []) reached written (ih more)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
