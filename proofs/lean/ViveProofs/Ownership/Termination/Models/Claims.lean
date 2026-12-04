-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Ordinary
import ViveProofs.Ownership.Termination.Source
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Check

/-!
# Representation premises at reached calls

A profile describes the required input cells and the promised
returned cells. An opaque supplier excludes divergence under
its input profile and establishes its output profile whenever
it returns. A lexical body passes these premises to every
reached child, preserving the profiles of preceding replies.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning)
open Results (Nominal Contract Profile Place Agrees)
open Ownership.Divergence (Busy)
open Exact.Paths (Walk Move Focus Outside)

variable {src : Meaning} {owner : Nominal}

abbrev Shape := Profile Place

def empty : Contract := ⟨[],fun _ => []⟩
def impossible (post : Bool → Shape) : Contract := ⟨[[]],post⟩

theorem emptySlots : Agrees [] owner s := by simp [Agrees,Profile.holds]
theorem impossibleSlots (bad : Agrees [[]] owner s) : False := by
  obtain ⟨_,mem,_⟩ := bad [] (.head _)
  cases mem

def Input (src : Meaning) (owner : Nominal) (n : String) (pre : Shape) (xs : Slots) :=
  Agrees pre owner xs ∧ (src.program.definition n = none → xs.size = (src.program.contracts n).width)

private theorem width (query : Exact.Seeks sigs sig loop env plan history point)
    (eq : point = .request (.procedure n) xs) : xs.size = (sigs n).width := by
  induction query with
  | request =>
    cases eq
    simp [Exact.Packet.values,Exact.inputs,Exact.packet,Exact.request,Exact.Signature.entry,Exact.entire]
  | returns => cases eq
  | call _ _ ih | test _ _ ih | enter _ ih | again _ ih => exact ih eq

theorem Input.request (point : src.program.Next name args prior (.request (.procedure n) xs))
    (ready : Agrees pre owner xs) : Input src owner n pre xs :=
  ⟨ready,fun _ => by obtain ⟨_,_,run⟩ := point; exact width run rfl⟩

def Beyond (src : Meaning) (policy : RunPolicy) (oracle : Provider.Oracle σ) (f : Focus σ) :=
  ∀ {ev b}, Walk (Move src.program (src.supply policy oracle)) f ev b → ¬ Outside src.program (Busy src.suppliers policy oracle) b

structure Claims (src : Meaning) (owner : Nominal) (name : String) (contract : Contract) : Prop where
  quiet : ∀ {args}, src.program.definition name = none → Input src owner name contract.input args → QuietAt src.suppliers name args
  emits : ∀ {σ} {policy} {oracle : Provider.Oracle σ} {args m h bit out n k}, Input src owner name contract.input args →
    Exact.Produces src.program (src.supply policy oracle) name args m h bit out n k → Agrees (contract.output bit) owner out
  reached : ∀ {σ} {policy} {oracle : Provider.Oracle σ} {args m h}, (src.program.definition name).isSome →
    Input src owner name contract.input args → Beyond src policy oracle (.start name args m h)

structure Summary (src : Meaning) (owner : Nominal) (name : String) where
  contract : Contract
  valid : Claims src owner name contract

def unavailable (src : Meaning) (owner : Nominal) (n : String) (post : Bool → Shape := fun _ => []) : Summary src owner n :=
  ⟨impossible post,by
    constructor
    · intro _ _ bad
      exact (impossibleSlots bad.1).elim
    · intro _ _ _ _ _ _ _ _ _ _ bad
      exact (impossibleSlots bad.1).elim
    · intro _ _ _ _ _ _ _ bad
      exact (impossibleSlots bad.1).elim⟩

def Implements (src : Meaning) (owner : Nominal) (key : String) (c : Contract) :=
  ∀ args, Agrees c.input owner args → args.size = (src.program.contracts key).width →
    Receives src.suppliers key args (fun b out => Agrees (c.output b) owner ((src.program.contracts key).projection.project out))

theorem opaqueOnly {supply : Vive.Compiler.Correspondence.Lexical.Owned.Supply σ} (opaque_ : p.definition name = none)
    (run : Exact.Produces p supply name args m h bit out n k) : supply name args m h bit out n k := by
  cases run with
  | external _ h => exact h
  | done req | call req _ _ | release req _ | item req _ _ | text req _ _ =>
    simp [Exact.Program.Next,Exact.Program.plan,Exact.Program.scripts,opaque_] at req

theorem Implements.claim (ready : Implements src owner name c) (opaque_ : src.program.definition name = none) :
    Claims src owner name c := by
  constructor
  · intro args _ before
    exact (ready args before.1 (before.2 opaque_)).1
  · intro _ _ _ args _ _ _ _ _ _ before run
    obtain ⟨raw,answer,rfl⟩ := opaqueOnly opaque_ run
    apply (ready args before.1 (before.2 opaque_)).2
    cases answer with
    | worker found local_ body => exact .worker found local_ body
    | native found leaf _ => exact .native found leaf
  · intro _ _ _ _ _ _ has
    simp [opaque_] at has

theorem plain (quiet : Quiet src.suppliers n) : Implements src owner n empty :=
  fun args _ _ => ⟨fun policy oracle => quiet policy oracle args,fun _ => emptySlots⟩

end ViveProofs.Ownership.Termination.Models
