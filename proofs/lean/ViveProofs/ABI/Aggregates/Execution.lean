-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Aggregates.Transitions
import ViveProofs.Renderer.Hosted.Service
import Vive.Core.Reference.Provider.Caller

/-! Terminating executions and prefixes of the issued resource worker.
The external service may be relational and stateful. The two machines
use the same response on each call and expose the same final state. -/
namespace ViveProofs.ABI.Aggregates.Providers
open Vive.Core Native Native.MappedC.Bodies Native.MappedC.Bodies.Providers Reference Reference.Machine
open ScalarC.Hosted (Catalog Supplies oracle)
open Vive.C.Mapped
open Body (Cells Space)
open Body.Providers (program dispatch)
open Vive.C.Scalar.Foreign (Host Trace responses)
open ViveProofs.ABI.Mapped.Bodies (Holds Related)
variable {registry : Catalog} {p : Checked} {ds : Option (List String)} {u : Vive.C.TranslationUnit}
variable {g : Image registry p name sym u ds} {m base : Memory} {space : Space} {policy : RunPolicy}
variable {service : Host σ} {st final : σ} {src : Next} {tgt : Body.State}

abbrev Run (u : Vive.C.TranslationUnit) (space : Space) (service : Host σ)
    (start : Body.State) (st : σ) (ok : Bool) (out : Cells) (final : σ) :=
  Trace (dispatch (program u) space) service start st (.returned ok out) final

abbrev Published (g : Image registry p name sym u ds) (m : Memory) (space : Space) (ok : Bool) (s : Slots) (out : Cells) :=
  Holds (unitInventory p u).schema space m (results g.root.proc ok) out s

theorem realized (sup : Supplies registry service)
    (ran : Provider.Execution p policy (oracle registry service) f stack m st out endMem final)
    (rel : Related g space base policy (.next f stack m) tgt) :
    ∃ ok slots dest, out = .returned ok slots ∧ endMem = base ∧ Run u space service tgt st ok dest final ∧
      Published g base space ok slots dest := by
  induction ran generalizing tgt with
  | stop last =>
    cases rel with
    | running valid inside size path held stack =>
      obtain ⟨_,taken,after_⟩ := (transitions sup valid inside size path held stack).forward last
      cases after_ with
      | returned live => exact ⟨_,_,_,rfl,rfl,.step rfl taken .refl,live⟩
  | next first _ ih =>
    cases rel with
    | running valid inside size path held stack =>
      obtain ⟨_,taken,after_⟩ := (transitions sup valid inside size path held stack).forward first
      obtain ⟨ok,slots,dest,answer,eq,more,live⟩ := ih after_
      exact ⟨ok,slots,dest,answer,eq,.step rfl taken more,live⟩

private theorem after_step (sup : Supplies registry service) (rel : Related g space base policy src tgt)
    (at_ : dispatch (program u) space .specified tgt = some effect_)
    (taken : Vive.C.Scalar.Foreign.Step service effect_ st out final) :
    ∃ f stack m next, src = .next f stack m ∧ Provider.Step p policy (oracle registry service) f stack m st next final ∧
      Related g space base policy next out := by
  cases rel with
  | returned => contradiction
  | running valid inside size path held parents =>
    cases Option.some.inj at_
    obtain ⟨_,run_,rel⟩ := (transitions sup valid inside size path held parents).reverse taken
    exact ⟨_,_,_,_,rfl,run_,rel⟩

theorem reflected (sup : Supplies registry service) (ran : Run u space service tgt st ok out final)
    (rel : Related g space base policy src tgt) :
    ∃ slots, Provider.After p policy (oracle registry service) src st (.returned ok slots) base final ∧
      Published g base space ok slots out := by
  unfold Run at ran
  generalize end_ : Body.State.returned ok out = last at ran
  induction ran generalizing src with
  | refl =>
    cases end_
    cases rel with
    | returned live => exact ⟨_,⟨rfl,rfl,rfl⟩,live⟩
  | step issued taken _ ih =>
    obtain ⟨_,_,_,_,rfl,edge,after_⟩ := after_step sup rel issued taken
    obtain ⟨slots,tail,pub⟩ := ih after_ end_
    exact ⟨slots,Provider.Execution.first.mpr ⟨_,_,edge,tail⟩,pub⟩

theorem ordinary (sup : Supplies registry service) (tr : Trace (dispatch (program u) space) service tgt st out final)
    (rel : Related g space base policy src tgt) : out ≠ .undefined ∧ out ≠ .trapped := by
  induction tr generalizing src with
  | refl => cases rel <;> constructor <;> intro h <;> cases h
  | step issued taken _ ih =>
    obtain ⟨_,_,_,_,_,_,after_⟩ := after_step sup rel issued taken
    exact ih after_

theorem defined (sup : Supplies registry service) (tr : Trace (dispatch (program u) space) service tgt st out final)
    (rel : Related g space base policy src tgt) : out ≠ .undefined := (ordinary sup tr rel).1

def Initial (g : Image registry p name sym u ds) (space : Space) (m : Memory) (c : Cells) (s : Slots) :=
  s.size = g.root.proc.decl.args.length ∧
    Holds (unitInventory p u).schema space m (inputs g.root.proc) c (entrySlots g.root.proc s)

abbrev Linked (u : Vive.C.TranslationUnit) (space : Space) (symbol : String) (cells : Cells) (h : Host σ) :=
  Run u space h (Body.start (program u).workers symbol cells)

theorem starts (given : Initial g space m cells args) :
    Related g space m policy (.next (frame g.root.proc args) [] m) (Body.start (program u).workers sym cells) :=
  ViveProofs.ABI.Mapped.Bodies.initial g given.1 given.2

end ViveProofs.ABI.Aggregates.Providers
