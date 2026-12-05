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

/-- A compiled host recipe carries its exact protected worker call
    into the resulting separate C unit. Inlined header bodies have an
    admission excluding parallelism (Packages.Environment.stateless_iff). -/
theorem packaged {r : Recipe} (host : r.host)
    (prepared : r.prepareUnit = .ok (graph,l)) (needs : Mask.required graph)
    (emitted : Vive.Compiler.Package.render r headers = .ok product) :
    ∃ q, graph.procedure r.roots.head!.1 = .ok q ∧ Enclosed (l.toModule.symbol q.decl.name) product.code := by
  obtain ⟨_,_,q,_,h⟩ := ABI.Packages.assembled r host emitted
  cases Except.ok.inj (h.prepared.symm.trans prepared)
  have built := h.wrapper
  rw [needs] at built
  exact ⟨q,h.selected,(host_issued built).context (definition_in_unit _ h.included)⟩

/-- Reusing range checks preserves the cancellation scope of the ordinary entry. -/
theorem packaged_companion {r : Recipe} (host : r.host) (requested : (form,reborrow) ∈ r.companions)
    (prepared : r.prepareUnit = .ok (graph,l)) (needs : Mask.required graph)
    (emitted : Vive.Compiler.Package.render r headers = .ok product) :
    ∃ q code, graph.procedure r.roots.head!.1 = .ok q ∧
      code ∈ product.unit.definitions ∧ Enclosed (l.toModule.symbol q.decl.name) code := by
  obtain ⟨_,_,q,_,h⟩ := ABI.Packages.assembled r host emitted
  cases Except.ok.inj (h.prepared.symm.trans prepared)
  obtain ⟨code,_,built,member⟩ := h.companion requested
  refine ⟨q,code,h.selected,member,?_⟩
  rw [needs] at built
  unfold HostABI.companion at built
  split at built
  · contradiction
  · simp only [pure_bind] at built
    obtain ⟨_,issued,last⟩ := Result.bind_ok built
    cases last
    exact host_issued issued

end ViveProofs.Protocols.Native
