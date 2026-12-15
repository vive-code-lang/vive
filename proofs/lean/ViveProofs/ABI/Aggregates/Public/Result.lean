-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Aggregates.Public.Entry

/-! The provider can inspect and update host state while private
    aggregate locals cross calls inside the group. The public
    receipt contains only the requested result words. -/
namespace ViveProofs.ABI.Aggregates.Public
open Vive.Core Native.ScalarC.Hosted Reference
open Vive.C.Mapped.Body (Cells)
open Vive.C.Scalar.Foreign (Service responses)
open Vive.Compiler.ValueABI (words)
open Vive.Compiler.Rendered.Aggregates.Public (Call)
open Tuple.Services (Returns Law)
variable {svc : Service σ} {xs : List UInt64} (c : Call src low root n k style action)

theorem published (objects : Tuple.Objects (adapter c) dst caller) (ranges : Tuple.DestinationsOK (adapter c) dst)
    (rep : Providers.Represents c.worker space m obs b dest) :
    Tuple.Receipt style dst caller n k ((adapter c).finish dst caller (Vive.C.Mapped.Words.status (.returned b dest))) obs := by
  obtain ⟨slots,rfl,held⟩ := rep
  rw [c.form.2.1]
  exact (ABI.Mapped.Words.publishes c.form.2.2 c.public_.shape held rfl objects ranges).receipt rfl |>.2

variable (size : xs.length = n) (host : Supplies (catalog src) (responses svc)) (objects : Tuple.Objects (adapter c) dst caller)
include size host objects

theorem correspondence (ok : Eligible c xs dst) :
    Law src root n k style policy svc (words xs) m st dst caller (run c svc xs dst caller st) := by
  constructor
  · intro obs endMem final source
    obtain ⟨same,b,cells,done,rep⟩ := Providers.source_to_c c.worker (inputs c xs) (initial c size) host source
    obtain ⟨fuel,execution⟩ := Renderer.Hosted.drive_of_trace done
    change job c svc xs st fuel = (.returned b cells,final) at execution
    have rec := published c objects ok.2 rep
    obtain ⟨status,fields,store,sent⟩ := Tuple.Profiles.observed rec
    refine ⟨same,status,fields,store,⟨fuel,?_⟩,sent ▸ rec⟩
    rw [accepted c size ok,execution,sent]
  · intro b fields store last done
    obtain ⟨fuel,hit⟩ := done
    rw [accepted c size ok] at hit
    generalize eq : job c svc xs st fuel = result at hit
    obtain ⟨state,final⟩ := result
    obtain ⟨pub_,rfl⟩ := Prod.mk.inj hit
    cases state with
    | undefined | trapped | running => cases pub_
    | returned flag data =>
      obtain ⟨obs,src_,rep⟩ := Providers.c_to_source c.worker (inputs c xs) (initial (m := m) c size) host
        (Renderer.Hosted.trace_of_drive eq) policy
      exact ⟨obs,src_,pub_ ▸ published c objects ok.2 rep⟩

theorem defined : (run c svc xs dst caller st fuel).1 ≠ .undefined := by
  by_cases ok : Eligible c xs dst
  · rw [accepted c size ok]
    cases eq : job c svc xs st fuel with
    | mk state final =>
      cases state with
      | running => intro bad; cases bad
      | trapped => exact (Providers.no_trap c.worker (initial (m := {}) c size) host (Renderer.Hosted.trace_of_drive eq) rfl).elim
      | undefined =>
        have safe := Providers.safe c.worker (initial (m := {}) c size) host (Renderer.Hosted.trace_of_drive eq)
        exact (safe rfl).elim
      | returned flag cells =>
        obtain ⟨_,_,rep⟩ := Providers.c_to_source c.worker (inputs c xs) (initial (m := {}) c size) host
          (Renderer.Hosted.trace_of_drive eq) {}
        obtain ⟨_,_,_,result⟩ := Tuple.Profiles.observed (published c objects ok.2 rep)
        rw [result]
        simp
  · rw [rejected c size ok]
    intro bad; cases bad

end ViveProofs.ABI.Aggregates.Public
