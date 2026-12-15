-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Intervals
import ViveProofs.Renderer.Views.ABI.Loans
import ViveProofs.Renderer.Views.ABI.Response
import ViveProofs.Renderer.Views.Group.Fuel

/-! # Public byte-view calls in emitted C

    `source_iff` relates the complete public C function to the source
    graph for callers admitted by the runtime-header guards. Inputs
    have their declared types and live byte backing. Each pointer
    result denotes a live, aligned uint64_t object. The word order
    is a host parameter. All pointers use the same allocation map.

    `returns` provides a C outcome for every completed source run.
    `refusal` retains the worker's final byte heap while preserving
    each result pointer. A marked structure contains the designated
    words and zeroes all other fields. `rejected` handles preflight failure
    before entering the worker. `defined` covers every fuel budget. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive Vive.Core Reference
open C.Views (Admitted Heap)
open C.Views.Public (Wrapper)
open Renderer.Optimization (Observation Completed)
variable {req : Compiler.Rendered.Request} {source : Checked} {root header : String}
variable (a : Artifact req source root origin profile) {clang : Bool}
variable (rt : C.Views.Runtime.Checked clang header) (macros : C.Scalar.Helpers)
variable {h : Caller} {m final : Memory} {policy : RunPolicy} {fuel : Nat} {obs : Observation} {reply : Reply} {heap : Heap}

structure Supplied (w : Wrapper) (h : Caller) (m : Memory) : Prop where
  args : Operands w h m
  destinations : Destinations w h m.regions
  admitted : Admitted h.addresses w.regions
  bounds : h.inBounds w.bounds

structure Effect (w : Wrapper) (h : Caller) (m : Memory) (obs : Observation) (final : Memory) (reply : Reply) (heap : Heap) : Prop where
  worker : Interleaving.Confined (writable w h) m final
  publication : Response w h obs final reply heap

include rt in
theorem rejected (e : Emission req source root origin profile) (bad : ¬ Admitted h.addresses e.header.wrapper.regions) :
    run e.product clang header macros fuel h heap = .returned (decline e.header.wrapper) heap := by
  have pass := e.header.checks.linked (Runtime.linked rt macros) h.addresses
  simp [run,e.header.last,e.header.parsed,rt.parsed,call,pass,bad]

theorem boundsAgree (h : Caller) (q : Proc) (within : ∀ r ∈ q.args.zipIdx, r.1.live → r.2 < h.inputs.length) :
    h.inBounds (Native.ObjectC.inputBounds q) ↔ h.domains q :=
  ViveProofs.Renderer.Objects.Public.intervals q h.scalars h.scalarValue (by
    intro key found live _
    simp [Caller.scalars,within key found live])

theorem intervals (e : Emission req source root origin profile) (length : h.inputs.length = e.header.wrapper.inputs.length) :
    h.inBounds e.header.wrapper.bounds ↔ h.domains e.original.decl := by
  rw [e.header.bounds]
  apply boundsAgree
  rintro ⟨slot,i⟩ found live
  have sig := signature e.header.layout
  have width := sig.arity
  have hit := List.mem_zipIdx_iff_getElem?.mp found
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  change i < h.inputs.length
  by_cases good : i < h.inputs.length
  · exact good
  obtain ⟨dst,at_,empty,_⟩ := sig.output (i-h.inputs.length) (by omega)
  rw [show e.header.wrapper.inputs.length + (i-h.inputs.length) = i by omega] at at_
  cases Option.some.inj (at_.symm.trans hit)
  change slot.live = true at live
  simp [live] at empty

include rt in
theorem outside (e : Emission req source root origin profile) (bad : ¬ h.inBounds e.header.wrapper.bounds) :
    run e.product clang header macros fuel h heap = .returned (decline e.header.wrapper) heap := by
  simp [run,e.header.last,e.header.parsed,rt.parsed,call,bad]

include rt in
private theorem entered (good : Supplied a.header.wrapper h m) :
    run a.product clang header macros fuel h heap = finish a.header.wrapper h
      (C.Views.Program.invoke a.product.unit.definitions a.header.wrapper.target fuel (h.actuals a.header.wrapper.outputs.length) heap) := by
  have pass := (a.header.checks.linked (Runtime.linked rt macros) h.addresses).mpr good.admitted
  simp [run,a.header.last,a.header.parsed,rt.parsed,call,pass,good.bounds,invoke,a.image.resolved,a.arguments,
    C.Views.Program.invoke,C.Views.Program.resolved]

private theorem exposure (ok : Supplied a.header.wrapper h m) (body : a.represents good c obs final)
    (edits : Interleaving.Confined (footprint a.image.definition.worker.params (h.actuals a.header.wrapper.outputs.length)) m final) :
    ∃ reply heap, finish a.header.wrapper h (.returned good c final.regions) = .returned reply heap ∧
      Effect a.header.wrapper h m obs final reply heap := by
  obtain ⟨reply,heap,done,result⟩ := finished body ok.admitted (fun mode => (ok.destinations mode).after edits)
  exact ⟨reply,heap,done,edits.weaken (fun _ _ => writes ok.args),result⟩

variable (ok : Supplied a.header.wrapper h m)
include rt ok

/-- Completion of the original source invocation produces a matching
    C reply and heap after publication of its results. -/
theorem returns (source_ : Completed source a.original policy (h.logical a.header.wrapper.outputs.length) m obs final) :
    ∃ fuel reply heap, run a.product clang header macros fuel h m.regions = .returned reply heap ∧
      Effect a.header.wrapper h m obs final reply heap := by
  obtain ⟨fuel,b,slots,ran,body,edits⟩ := a.source_to_c (ok.args.entry ok.admitted) source_
  obtain ⟨reply,heap,done,effect⟩ := exposure a ok body edits
  exact ⟨fuel,reply,heap,by rw [entered a rt macros ok,ran]; exact done,effect⟩

theorem returns_more (done : run a.product clang header macros fuel h m.regions = .returned reply heap) (more : fuel ≤ k) :
    run a.product clang header macros k h m.regions = .returned reply heap := by
  rw [entered a rt macros ok] at done ⊢
  cases ran : C.Views.Program.invoke a.product.unit.definitions a.header.wrapper.target fuel (h.actuals a.header.wrapper.outputs.length) m.regions <;>
    rw [ran] at done <;> try contradiction
  rw [Group.invoke_more ran more]
  exact done

/-- Every public C reply describes an actual completed source call. -/
theorem reflects (policy : RunPolicy) (ret : run a.product clang header macros fuel h m.regions = .returned reply heap) :
    ∃ seen after, Completed source a.original policy (h.logical a.header.wrapper.outputs.length) m seen after ∧
      Effect a.header.wrapper h m seen after reply heap := by
  rw [entered a rt macros ok] at ret
  cases ran : C.Views.Program.invoke a.product.unit.definitions a.header.wrapper.target fuel (h.actuals a.header.wrapper.outputs.length) m.regions <;>
    rw [ran] at ret <;> try contradiction
  obtain ⟨result,final,src,rfl,body,edits⟩ := a.c_to_source (ok.args.entry ok.admitted) policy ran
  obtain ⟨out,after,done,effect⟩ := exposure a ok body edits
  cases done.symm.trans ret
  exact ⟨result,final,src,effect⟩

theorem source_iff (policy : RunPolicy) :
    (∃ fuel, run a.product clang header macros fuel h m.regions = .returned reply heap) ↔
    ∃ seen after, Completed source a.original policy (h.logical a.header.wrapper.outputs.length) m seen after ∧
      Effect a.header.wrapper h m seen after reply heap := by
  constructor
  · rintro ⟨fuel,done⟩
    exact reflects a rt macros ok policy done
  · rintro ⟨seen,after,done,effect⟩
    obtain ⟨fuel,_,_,run,got⟩ := returns a rt macros ok done
    obtain ⟨rfl,rfl⟩ := unique effect.publication got.publication
    exact ⟨fuel,run⟩

theorem defined (fuel : Nat) : run a.product clang header macros fuel h m.regions ≠ .undefined := by
  let policy : RunPolicy := {}
  rw [entered a rt macros ok]
  cases ran : C.Views.Program.invoke a.product.unit.definitions a.header.wrapper.target fuel (h.actuals a.header.wrapper.outputs.length) m.regions with
  | running _ => simp [finish]
  | undefined => exact (a.defined (ok.args.entry ok.admitted) policy fuel ran).elim
  | returned _ _ _ =>
    obtain ⟨obs,final,_,rfl,body,edits⟩ := a.c_to_source (ok.args.entry ok.admitted) policy ran
    obtain ⟨_,_,done,_⟩ := exposure a ok body edits
    rw [done]
    simp

theorem refusal (done : Completed source a.original policy (h.logical a.header.wrapper.outputs.length) m (some (false,xs)) final) :
    ∃ fuel, run a.product clang header macros fuel h m.regions = .returned (refusalReply a.header.wrapper (fields a.header.wrapper xs)) final.regions ∧
      (a.header.wrapper.byValue = false → ∀ i < a.header.wrapper.outputs.length, h.read i final.regions = h.read i m.regions) := by
  obtain ⟨fuel,_,_,ret,effect⟩ := returns a rt macros ok done
  obtain ⟨rfl,rfl⟩ := effect.publication
  exact ⟨fuel,ret,fun mode _ bound => read_preserved ok.admitted effect.worker mode bound⟩

end ViveProofs.Renderer.Views.ABI
