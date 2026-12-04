-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Produced

/-!
# Normalization of clients that create and consume private resources

The checker selects one producer, derives its family of
possible successful payloads, and validates other raw
calls against that family. The lexical proof checks that
each consumer receives a resource satisfying its premise.
The resulting root theorem accepts every source input.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning)
open Results (Nominal Contract Profile Place Agrees)
open Ownership.Divergence (Busy)
open Exact.Paths (Walk Move Focus Outside)

variable {src : Meaning} {owner : Nominal}

namespace Produced

private def required? (p : Producer src) (n : String) (opaque_ : src.program.definition n = none) :
    Option (Summary src (domain p.family) n) := do
  let q ← src.suppliers.findProc? n
  for (arg,i) in q.decl.args.zipIdx do
    if arg.live && arg.ty == p.type then
      if let some ⟨h⟩ := accepts src n i p.family then return ⟨required i,h.claim opaque_⟩
  none

def methods (p : Producer src) (names : Exact.Termination.Names (Quiet src.suppliers)) : Methods src (domain p.family) := fun k =>
  match h : src.program.definition k with
  | some _ => unavailable src _ k
  | none =>
    if eq : k = p.key then
      ⟨p.output,Implements.claim (by cases eq; exact p.created) h⟩
    else
      match names k with
      | .ok ⟨proof⟩ => ⟨empty,(plain proof).claim h⟩
      | .error _ => (required? p k h).getD (unavailable src _ k)

def use (p : Producer src) (name : String) (root : (src.program.definition name).isSome)
    (local_ : Relative src (fun _ => True) name) : Result (PLift (Normalized src name)) := do
  let table := methods p (checkWorkers src.suppliers)
  let ⟨ok⟩ ← Models.read table name []
  return ⟨by
    intro σ policy oracle args mem host path
    obtain ⟨_,_,w,div⟩ := local_.external.mp path
    have fit : Input src (domain p.family) name [] args := ⟨emptySlots,fun bad => by simp [bad] at root⟩
    exact (ok.claimed root).reached root fit w div⟩

def discover (src : Meaning) (name : String) : Option (PLift (Normalized src name)) := do
  if root : (src.program.definition name).isSome then
    let ⟨local_⟩ ← (Termination.client src name).toOption
    for q in src.suppliers.procs do
      let n := q.decl.name
      let signature := src.program.contracts n
      if (src.program.definition n).isNone && signature.width = q.decl.args.length then
        for (arg,i) in q.decl.args.zipIdx do
          if !arg.live && (signature.exit true).active i && (arg.ty matches .named ..) then
            if let some p := candidate src n i arg.ty then
              if let .ok ok := use p name root local_ then return ok
  none

end Produced

end ViveProofs.Ownership.Termination.Models
