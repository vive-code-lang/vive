-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Results
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical.Assurance

/-!
# Source result domains under typed deployment

The source result proof reads the authored declaration and its
independent protocol. `endorse` checks the result using only
the physical input roles and returned roles of the typed graph.
The resulting proof covers both the source interpretation and
the deployed Reference execution. For a resource, the default
interpretation requires its value to inhabit the physical type
assigned to its Surface name. The `needs` flag records any
additional Surface domains required of the input.
-/
namespace ViveProofs.Ownership.Results
open Vive.Core Reference

open Vive.Compiler.Correspondence
open ViveProofs.Expressions.Resources (Text Certificate CompiledEmits)
open Lexical.Owned
open Lexical.Owned.Results (Nominal Agrees wrapped)
open Lexical.Owned.Results.Physical (Admits represents pre Assurance)

variable {txt : Text} {source : ResultProof txt name} {c : Certificate txt compiled name target}
variable {policy : RunPolicy} {oracle : Provider.Oracle σ}

abbrev Endorsement (source : ResultProof txt name) (c : Certificate txt compiled name target) :=
  Assurance source.selected c.verified.labels.workers c.verified.worker.decl

def endorse (source : ResultProof txt name) (c : Certificate txt compiled name target) : Result (Endorsement source c) :=
  Lexical.Owned.Results.Physical.assure source.selected c.verified.labels.workers c.verified.worker.decl

theorem ResultProof.deliveredAt (source : ResultProof txt name) (read_ : txt.read name = .ok front)
    (v : ViveProofs.Expressions.Resources.Verified front g name target) (inputs : FrameOccupancy.Composition.Inputs g.records v.worker.decl args)
    (supplies : Provider.Supplies g oracle (Typed.Reply g.records))
    (result : Exact.Emits source.program name g policy oracle v.worker args m h bit out n k) :
    Exact.Produces source.program (Exact.delivered source.program v.labels.workers) name args m h bit out n k := by
  rw [←source.original read_] at result ⊢
  let ctx := v.session policy inputs supplies m h
  refine v.family.typedReplies ctx (front.program.value v.included) ?_
  obtain ⟨raw,ran,eq⟩ := result
  exact ⟨raw,(v.link.returned v.entry v.deployed).mpr ran,eq⟩

theorem ResultProof.delivered (source : ResultProof txt name) (valid : c.accepts args oracle)
    (result : txt.produces policy oracle name args m h bit out n k) :
    Exact.Produces source.program (Exact.delivered source.program c.verified.labels.workers)
      name args m h bit out n k := by
  simp [Text.produces,c.read] at result
  apply source.deliveredAt c.read c.verified valid.1 valid.2
  rw [←source.original c.read]
  exact (c.verified.emits_iff valid.1 valid.2).mp result

namespace Endorsement

variable (e : Endorsement source c)

def interpretation (_ : Endorsement source c) :=
  represents c.graph.records source.selected.proof.src.types

def requires (θ : Nominal) (args : Slots) :=
  Admits c.graph.records source.selected.proof.src.types e.roles θ ∧ Agrees (pre source.selected e.needs) θ args

theorem manifest (free : e.needs = false) : e.requires e.interpretation args := by
  refine ⟨fun _ _ _ h => h,?_⟩
  simp [pre,free,Agrees,Lexical.Owned.Results.Profile.holds]

theorem payload (valid : c.accepts args oracle) (profile : e.requires θ args)
    (run : txt.produces policy oracle name args m h true out n k) : source.selected.proof.accepts θ out :=
  e.establishes (by rw [c.verified.records]; exact profile.1) (by rw [c.verified.records]; exact valid.1) profile.2 (source.delivered valid run)

theorem deployed (valid : c.accepts args oracle) (profile : e.requires θ args)
    (run : CompiledEmits txt.program compiled name target policy oracle args m h true out n k) :
    source.selected.proof.accepts θ out :=
  e.payload valid profile ((c.emits_iff valid).mpr run)

theorem packet (copy : source.selected.copyable) (valid : c.accepts args oracle) (profile : e.requires θ args)
    (run : txt.produces policy oracle name args m h true out n k) :
    ∃ ws, out.toList.drop (source.program.contracts name).first = ws.map wrapped ∧
      Lexical.Results.Holds (Lexical.Shape.read source.selected.proof.src.types source.selected.proof.src.fn.result) ws :=
  source.selected.packet_of_payload copy (e.payload valid profile run) (source.selected.size (source.delivered valid run))

theorem declared (valid : c.accepts args oracle) (input : Agrees source.selected.proof.header.input e.interpretation args)
    (run : CompiledEmits txt.program compiled name target policy oracle args m h true out n k) :
    source.selected.proof.accepts e.interpretation out := by
  refine e.deployed valid ⟨fun _ _ _ h => h,?_⟩ run
  cases condition : e.needs <;> simp [pre,condition,Agrees,Lexical.Owned.Results.Profile.holds] at input ⊢
  exact input

theorem parametric (free : e.needs = false) (open_ : e.roles = []) (valid : c.accepts args oracle)
    (run : CompiledEmits txt.program compiled name target policy oracle args m h true out n k) :
    source.selected.proof.accepts θ out :=
  e.deployed valid (by simp [requires,Admits,open_,pre,free,Agrees,Lexical.Owned.Results.Profile.holds]) run

theorem typed (free : e.needs = false) (valid : c.accepts args oracle)
    (run : CompiledEmits txt.program compiled name target policy oracle args m h true out n k) :
    source.selected.proof.accepts e.interpretation out :=
  e.deployed valid (e.manifest free) run

end Endorsement

end ViveProofs.Ownership.Results
