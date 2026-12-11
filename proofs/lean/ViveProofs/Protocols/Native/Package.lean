-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Native.Source
import ViveProofs.Packages.Environment
import ViveProofs.ABI.Packages.Emission

/-! The package emitter uses the imported worker's concurrency flag when
    deciding whether an external host entry requires a cancellation scope. -/
namespace ViveProofs.Protocols.Native

open Vive.Core
open Vive.Core.Native
open Vive.Compiler.Package (Recipe)

private theorem no_instruction (a : Nat) (i : Instr) : ¬Packages.Environment.Instruction a i 2 := by
  cases i with
  | step op yes no =>
    cases op <;> simp [Packages.Environment.Instruction]
  | _ => simp [Packages.Environment.Instruction]

theorem local_parallel (q : CheckedProc) : Mask.concurrent q ↔ (Vive.Compiler.Package.localFlags q).testBit 2 := by
  rw [Packages.Environment.local_iff]
  unfold Packages.Environment.Direct Mask.concurrent
  cases q.decl.nativeLeaf with
  | none => simp [Packages.Environment.Provider,no_instruction]
  | some x => cases x <;> simp [Packages.Environment.Provider,no_instruction]

/-- A compiled host recipe carries its protected call or frame dispatch
    into the resulting separate C unit. Inlined header bodies have an
    admission excluding parallelism (Packages.Environment.stateless_iff). -/
theorem packaged {r : Recipe} (host : r.host)
    (prepared : r.prepareUnit policy = .ok (graph,l)) (needs : Mask.required graph)
    (emitted : Vive.Compiler.Package.render r headers policy = .ok product) :
    ∃ q, graph.procedure r.root = .ok q ∧ ProtectedRoute r.symbol (l.toModule.symbol q.decl.name) product.code r.sharedFrame := by
  obtain ⟨_,_,q,_,h⟩ := ABI.Packages.assembled r host emitted
  cases Except.ok.inj (h.prepared.symm.trans prepared)
  have built := h.wrapper
  rw [needs,Bool.true_or] at built
  have present := definition_in_unit _ h.included
  refine ⟨q,h.selected,?_⟩
  rw [← ABI.Packages.hostWorker_name (r := r) (q := q)]
  rcases host_route built with enclosed|⟨split,b,target,forwarded⟩
  · exact .inl (enclosed.context present)
  · exact .inr ⟨split,b,target,forwarded.trans present⟩

/-- Reusing range checks preserves the cancellation scope of the ordinary entry. -/
theorem packaged_companion {r : Recipe} (host : r.host) (requested : (form,reborrow) ∈ r.companions)
    (prepared : r.prepareUnit policy = .ok (graph,l)) (needs : Mask.required graph)
    (emitted : Vive.Compiler.Package.render r headers policy = .ok product) :
    ∃ q code, graph.procedure r.root = .ok q ∧
      code ∈ product.unit.definitions ∧ ProtectedRoute r.symbol (l.toModule.symbol q.decl.name) code
        (if form.prepared then form == .bound .dispatch else r.sharedFrame) := by
  obtain ⟨_,_,q,_,h⟩ := ABI.Packages.assembled r host emitted
  cases Except.ok.inj (h.prepared.symm.trans prepared)
  obtain ⟨code,_,built,member⟩ := h.companion requested
  refine ⟨q,code,h.selected,member,?_⟩
  rw [needs,Bool.true_or] at built
  unfold HostABI.companion at built
  split at built
  · cases built
  · simp only [pure_bind] at built
    obtain ⟨_,issued,last⟩ := Result.bind_ok built
    cases last
    rw [← ABI.Packages.hostWorker_name (r := r) (q := q)]
    exact host_route issued

/-- Each executor assigned to a separate worker protects its invocation and publication. -/
theorem packaged_executor {r : Recipe} (worker : r.host = false) (requested : frame ∈ r.splitFrames)
    (prepared : r.prepareUnit policy = .ok (graph,l)) (needs : Mask.required graph)
    (emitted : Vive.Compiler.Package.render r headers policy = .ok product) :
    ∃ q w, graph.procedure r.root = .ok q ∧
      HostABI.exportWrapper l.toModule q frame.symbol
        {protectCancellation := true, form := .bound .execute, reborrow := frame.reborrow} = .ok w ∧
      w.code ∈ product.unit.definitions ∧ Enclosed (l.toModule.symbol q.decl.name) w.code := by
  obtain ⟨_,_,q,w,unit,found,built,present⟩ := ABI.Packages.execute_included r worker requested emitted
  cases Except.ok.inj (unit.symm.trans prepared)
  rw [needs,Bool.true_or] at built
  exact ⟨q,w,found,built,present,host_issued built⟩

end ViveProofs.Protocols.Native
