-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Stages
import ViveProofs.Renderer.Views.Runtime

namespace ViveProofs.Renderer.Objects
namespace Public
open Vive Core Reference
open Compiler.Rendered.ObjectExports (Artifact prepare invoke_prepared)
open C.Objects.Public (Pointer preflight release)
open C.Objects.Machine (Bases)
open Optimization (Completed)
variable {p : Checked} {l : Native.Lowering} {e : Artifact p l root symbol action}

def admitted (e : Artifact p l root symbol action) (args : Slots) (dst : Nat → Pointer) (base : Bases) :=
  C.Objects.Public.Admitted e.wrapper.header.parameters (prepare args dst) base

theorem preflight_iff (e : Artifact p l root symbol action) (helpers : C.Views.Helpers.Linked h) :
    preflight e.wrapper.header (prepare args dst) base h ↔ admitted e args dst base :=
  e.wrapper.guards.admits helpers

/-- The pointer guards can also be interpreted using the checks
    reconstructed from the active runtime header. -/
theorem runtime (e : Artifact p l root symbol action) (rt : C.Views.Runtime.Checked clang header)
    (macros : C.Scalar.Helpers) :
    preflight e.wrapper.header (prepare args dst) base (rt.library.link macros) ↔ admitted e args dst base :=
  preflight_iff e (Views.Runtime.linked rt macros)

theorem declined (helpers : C.Views.Helpers.Linked h) (refusal : ¬admitted e args dst base) (fuel : Nat) :
    issued e args dst base m fuel h = .returned false m.regions := by
  simp [issued,C.Objects.Public.run,e.wrapper.parsed,C.Objects.Public.invoke,preflight_iff e helpers,refusal]

theorem entered (helpers : C.Views.Helpers.Linked h) (accept : admitted e args dst base) (fuel : Nat) :
    issued e args dst base m fuel h =
      C.Objects.Public.release e.wrapper.header (prepare args dst) base (execute l root e.unit.unit base args m fuel) := by
  simp [issued,C.Objects.Public.run,e.wrapper.parsed,C.Objects.Public.invoke,e.wrapper.invokes,
    preflight_iff e helpers,accept,invoke_prepared]

/-- One fuel-limited call under an admissible public ABI. It is
    either still executing a defined worker prefix, or has produced
    the exact original source result and published its outputs. -/
theorem execution (helpers : C.Views.Helpers.Linked h) (accept : admitted e args dst base)
    (init : Initial e args dst base m) (policy : RunPolicy) (fuel : Nat) :
    (∃ f, execute l root e.unit.unit base args m fuel = .running f ∧ issued e args dst base m fuel h = .pending f) ∨
    ∃ flag bytes slots final, issued e args dst base m fuel h = .returned flag bytes ∧
      Completed p e.worker.link.original policy args m (some (flag,slots)) final ∧
      writeback e args dst base flag slots final.regions = some bytes := by
  rw [entered helpers accept]
  cases done : execute l root e.unit.unit base args m fuel with
  | undefined => exact (Objects.defined e.worker init.values fuel done).elim
  | running f => exact .inl ⟨f,rfl,rfl⟩
  | returned ok cells heap =>
    obtain ⟨slots,final,source,eq,values⟩ := c_to_source e.worker init.values policy done
    obtain ⟨bytes,target,call⟩ := available init done values
    exact .inr ⟨ok,bytes,slots,final,call,source,eq ▸ target⟩

theorem defined (helpers : C.Views.Helpers.Linked h) (init : admitted e args dst base → Initial e args dst base m)
    (fuel : Nat) : issued e args dst base m fuel h ≠ .undefined := by
  by_cases accept : admitted e args dst base
  · rcases execution helpers accept (init accept) {} fuel with ⟨_,_,h⟩ | ⟨_,_,_,_,h,_⟩ <;> rw [h] <;> intro e <;> cases e
  · rw [declined helpers accept]; intro e; cases e

theorem produces {result : Optimization.Observation} (helpers : C.Views.Helpers.Linked h) (accept : admitted e args dst base)
    (init : Initial e args dst base m)
    (done : Completed p e.worker.link.original policy args m result final) :
    ∃ fuel flag slots bytes, result = some (flag,slots) ∧
      issued e args dst base m fuel h = .returned flag bytes ∧
      writeback e args dst base flag slots final.regions = some bytes := by
  obtain ⟨fuel,flag,slots,values,obs,ran,same⟩ := source_to_c e.worker init.values done
  obtain ⟨bytes,pub,call⟩ := available init ran same
  exact ⟨fuel,flag,slots,bytes,obs,by rw [entered helpers accept,ran,call],pub⟩

/-- Public C return expressed on the original selected source graph.
    A failed range or geometry test makes no worker call. A completed
    worker publishes results only on success. Its preceding memory
    edits are observable on either status. -/
def Answer (e : Artifact p l root symbol action) (args : Slots) (dst : Nat → Pointer) (base : Bases)
    (policy : RunPolicy) (m : Memory) (flag : Bool) (bytes : Array ByteArray) :=
  (¬admitted e args dst base ∧ flag = false ∧ bytes = m.regions) ∨
  (admitted e args dst base ∧ ∃ slots final,
    Completed p e.worker.link.original policy args m (some (flag,slots)) final ∧
    writeback e args dst base flag slots final.regions = some bytes)

theorem returns (helpers : C.Views.Helpers.Linked h) (init : admitted e args dst base → Initial e args dst base m)
    (policy : RunPolicy) :
    (∃ fuel, issued e args dst base m fuel h = .returned flag bytes) ↔ Answer e args dst base policy m flag bytes := by
  constructor
  · rintro ⟨fuel,done⟩
    by_cases accept : admitted e args dst base
    · rcases execution helpers accept (init accept) policy fuel with ⟨_,_,go⟩ | ⟨_,_,slots,final,go,rest⟩
      · cases go.symm.trans done
      · cases go.symm.trans done
        exact .inr ⟨accept,slots,final,rest⟩
    · cases (declined helpers accept fuel).symm.trans done
      exact .inl ⟨accept,rfl,rfl⟩
  · rintro (⟨no,rfl,rfl⟩|⟨yes,slots,final,source,match_⟩)
    · exact ⟨0,declined helpers no 0⟩
    · obtain ⟨fuel,_,_,_,eq,call,pub⟩ := produces helpers yes (init yes) source
      cases eq
      cases pub.symm.trans match_
      exact ⟨fuel,call⟩

end Public

end ViveProofs.Renderer.Objects
