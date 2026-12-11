-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonOutput.Value
import ViveProofs.Ownership.Termination.Models.Client

/-!
# Transporting library model proposals through supplier correspondence

A library model can match the concrete worker in the linked
graph, including its explicit lifetime ends and jump sites.
The text-level certificate proves agreement of every ordinary
supplier response and of possible supplier divergence. With
the same authored declarations the two lexical executions
therefore have identical possible divergence. An input
profile proved on either graph applies to the text meaning.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open ViveProofs.Expressions.Resources (Meaning Verified)
open Ownership.Divergence (Possible)

variable {src : Meaning}

def actual (c : Verified src g name target) : Meaning := {src with suppliers := c.labels.workers}

theorem agrees (c : Verified src g name target) :
    src.diverges policy oracle name args mem h ↔ (actual c).diverges policy oracle name args mem h := by
  change _ ↔ Possible src.program c.labels.workers policy oracle name args mem h
  unfold Meaning.diverges Possible
  rw [c.providers _ policy oracle,c.coupled.busy policy oracle]

def transfer (c : Verified src g name target) (model : Certificate (actual c) name) : Certificate src name :=
  ⟨model.inputs,fun _ _ _ _ _ ok inf => model.settled _ _ _ _ _ ok ((agrees c).mp inf)⟩

def verified (c : Verified src g name target) : Result (Certificate src name) := do
  match check (actual c) name with
  | .ok model => return transfer c model
  | .error why =>
    match check src name with
    | .ok model => return model
    | .error _ => throw why

open Vive.JsonOutput (object encode)
open Vive.Compiler.Correspondence.Lexical.Owned.Results (Place)

def location : Place → Vive.JsonOutput.Value
  | .slot i => object [("slot",encode i)]
  | .field p i => object [("base",location p),("field",encode i)]
  | .deref p => object [("deref",location p)]

def Requirement.json (r : Requirement) := object [("place",location r.place),("model",encode r.model)]

def Certificate.requirements (c : Certificate src name) := Vive.JsonOutput.Value.array (c.inputs.map Requirement.json)

end ViveProofs.Ownership.Termination.Models
