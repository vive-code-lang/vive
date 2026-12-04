-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Results.Deployment
import ViveProofs.Ownership.Results.HostInputs.Binding

/-!
# Source result domains for an actual host invocation

The lexical proof can use the canonical fields supplied through
host inputs. `endorseHost` checks this option using the declaration
and record table of the selected graph. The public host binder
provides the required shapes, including Boolean fields reached
through nested records or slices.

`HostEndorsement.projected` accepts any typed invocation with
the required host input profiles. `HostEndorsement.bound` covers
the complete frame emitted by the binder, deriving both the
ordinary input types and the canonical host profiles.
-/
namespace ViveProofs.Ownership.Results
open Vive.Core Reference

open Vive.Compiler.Correspondence
open ViveProofs.Expressions.Resources (Text Certificate CompiledEmits)
open ViveProofs.HostEntry (HostProducts Initial)
open Lexical.Owned.Results (Agrees Nominal)
open Lexical.Owned.Results.Physical (Admits represents Support)

variable {txt : Text} {source : ResultProof txt name} {c : Certificate txt compiled name target}
variable {policy : RunPolicy} {oracle : Provider.Oracle σ}

def hostPremise (c : Certificate txt compiled name target) :=
  Lexical.Owned.Results.HostValues.bound c.graph.records c.verified.worker.decl

structure HostEndorsement (source : ResultProof txt name) (c : Certificate txt compiled name target) where
  proof : Support source.selected c.verified.labels.workers c.verified.worker.decl (hostPremise c)
  forms : HostProducts c.graph.records
  notes : Typing.Notes
  typed : Typing.WellTyped c.graph target notes

private instance : Decidable (HostProducts records) := by unfold HostProducts; infer_instance

def endorseHost (source : ResultProof txt name) (c : Certificate txt compiled name target) :
    Result (HostEndorsement source c) := do
  let profile := hostPremise c
  if profile.isEmpty then throw "no host input declarations"
  let proof ← Lexical.Owned.Results.Physical.support source.selected c.verified.labels.workers c.verified.worker.decl profile
  if forms : HostProducts c.graph.records then
    let typing ← (Typing.certify c.graph target).mapError (·.reason)
    return ⟨proof,forms,typing.val,typing.property⟩
  else throw "host declaration requires a record product"

namespace HostEndorsement

variable (e : HostEndorsement source c)

def interpretation (_ : HostEndorsement source c) := represents c.graph.records source.selected.proof.src.types

def host (_ : HostEndorsement source c) (θ : Nominal) (args : Slots) := Agrees (hostPremise c) θ args

theorem sourceValue (valid : c.accepts args oracle) (vocabulary : Admits c.graph.records source.selected.proof.src.types e.proof.roles θ)
    (declared : e.host θ args) (run : txt.produces policy oracle name args m h true out n k) : source.selected.proof.accepts θ out :=
  e.proof.establishes (by rw [c.verified.records]; exact vocabulary) (by rw [c.verified.records]; exact valid.1)
    declared (source.delivered valid run)

theorem projected (valid : c.accepts args oracle) (declared : e.host e.interpretation args)
    (run : CompiledEmits txt.program compiled name target policy oracle args m h true out n k) :
    source.selected.proof.accepts e.interpretation out :=
  e.sourceValue valid (fun _ _ _ h => h) declared ((c.emits_iff valid).mpr run)

theorem bound (bind : Initial c.graph c.verified.worker.decl values args m)
    (replies : Provider.Supplies c.graph oracle (Typed.Reply c.graph.records))
    (run : CompiledEmits txt.program compiled name target policy oracle args m h true out n k) :
    source.selected.proof.accepts e.interpretation out :=
  e.projected ⟨bind.typed e.forms e.typed c.verified.selected,replies⟩ (HostInputs.initial bind) run

end HostEndorsement

end ViveProofs.Ownership.Results
