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

theorem intervals (q : Proc) (args : C.Objects.Public.Arguments) (raw : Nat → UInt64)
    (supplied : ∀ r ∈ q.args.zipIdx, r.1.live → r.1.ty.intDomain?.isSome → args[r.2]? = some (.number (raw r.2))) :
    C.Objects.Public.inBounds (Native.ObjectC.inputBounds q) args ↔
      ∀ r ∈ q.args.zipIdx, r.1.live → ∀ d ∈ r.1.ty.intDomain?, d.contains (d.rep.decode (raw r.2)) := by
  rw [C.Objects.Public.inBounds,Native.ObjectC.inputBounds,List.all_flatMap,List.all_eq_true]
  apply forall_congr'
  rintro ⟨s,i⟩
  apply imp_congr_right
  intro member
  by_cases live : s.live
  · cases dom : s.ty.intDomain? with
    | none => simp [live,dom]
    | some d =>
      have value : args[i]? = some (.number (raw i)) := supplied (s,i) member live (by simp [dom])
      simp [live,dom,List.all_map,Function.comp_def,value,Native.ObjectC.restricted]
  · simp [live]

def admitted (e : Artifact p l root symbol action) (args : Slots) (dst : Nat → Pointer) (base : Bases) :=
  C.Objects.Public.inBounds (Native.ObjectC.inputBounds e.worker.link.original.decl) (prepare args dst) ∧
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

/-- Publish a returned tuple on success. A source fault becomes
    public refusal, with the worker's final bytes visible. -/
def publication (e : Artifact p l root symbol action) (args : Slots) (dst : Nat → Pointer)
    (base : Bases) (result : Optimization.Observation) (bytes : Array ByteArray) :=
  match result with
  | none => some (false,bytes)
  | some (ok,vals) => (writeback e args dst base ok vals bytes).map (ok,·)

/-- One fuel-limited call under an admissible public ABI. It is
    either still executing a defined worker prefix, or has produced
    the exact original source result and published its outputs. -/
theorem execution (helpers : C.Views.Helpers.Linked h) (accept : admitted e args dst base)
    (init : Initial e args dst base m) (policy : RunPolicy) (fuel : Nat) :
    (∃ f, execute l root e.unit.unit base args m fuel = .running f ∧ issued e args dst base m fuel h = .pending f) ∨
    ∃ flag bytes result final, issued e args dst base m fuel h = .returned flag bytes ∧
      Completed p e.worker.link.original policy args m result final ∧
      publication e args dst base result final.regions = some (flag,bytes) := by
  rw [entered helpers accept]
  cases done : execute l root e.unit.unit base args m fuel with
  | undefined => exact (Objects.defined e.worker init.values fuel done).elim
  | running f => exact .inl ⟨f,rfl,rfl⟩
  | fault values heap =>
    obtain ⟨signed,final,source,rfl⟩ := targetFault e.worker init.values policy done
    exact .inr ⟨false,_,none,final,C.Objects.Public.aborted (e.wrapper.reports signed),source,rfl⟩
  | returned ok cells heap =>
    obtain ⟨slots,final,source,eq,values⟩ := c_to_source e.worker init.values policy done
    obtain ⟨bytes,target,call⟩ := available init done values
    exact .inr ⟨ok,bytes,_,final,call,source,by simp [publication,←eq,target]⟩

theorem defined (helpers : C.Views.Helpers.Linked h) (init : admitted e args dst base → Initial e args dst base m)
    (fuel : Nat) : issued e args dst base m fuel h ≠ .undefined := by
  by_cases accept : admitted e args dst base
  · rcases execution helpers accept (init accept) {} fuel with ⟨_,_,h⟩ | ⟨_,_,_,_,h,_⟩ <;> rw [h] <;> intro e <;> cases e
  · rw [declined helpers accept]; intro e; cases e

theorem produces {result : Optimization.Observation} (helpers : C.Views.Helpers.Linked h) (accept : admitted e args dst base)
    (init : Initial e args dst base m)
    (done : Completed p e.worker.link.original policy args m result final) :
    ∃ fuel flag bytes, issued e args dst base m fuel h = .returned flag bytes ∧
      publication e args dst base result final.regions = some (flag,bytes) := by
  cases result with
  | none =>
    obtain ⟨signed,fuel,_,out⟩ := sourceFault e.worker init.values done
    exact ⟨fuel,false,_,by rw [entered helpers accept,out,C.Objects.Public.aborted (e.wrapper.reports signed)],rfl⟩
  | some pair =>
    obtain ⟨flag,slots⟩ := pair
    obtain ⟨fuel,values,ran,same⟩ := source_to_c e.worker init.values done
    obtain ⟨bytes,pub,call⟩ := available init ran same
    exact ⟨fuel,flag,bytes,by rw [entered helpers accept,ran,call],by simp [publication,pub]⟩

/-- Public C return expressed on the original selected source graph.
    A failed range or geometry test makes no worker call. A completed
    worker publishes results only on success. Its preceding memory
    edits are observable on either status. -/
def Answer (e : Artifact p l root symbol action) (args : Slots) (dst : Nat → Pointer) (base : Bases)
    (policy : RunPolicy) (m : Memory) (flag : Bool) (bytes : Array ByteArray) :=
  (¬admitted e args dst base ∧ flag = false ∧ bytes = m.regions) ∨
  (admitted e args dst base ∧ ∃ result final,
    Completed p e.worker.link.original policy args m result final ∧
    publication e args dst base result final.regions = some (flag,bytes))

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
    · obtain ⟨fuel,_,_,call,pub⟩ := produces helpers yes (init yes) source
      cases pub.symm.trans match_
      exact ⟨fuel,call⟩

end Public

end ViveProofs.Renderer.Objects
