-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Native.Source
import ViveProofs.Packages.Environment
import Vive.Compiler.Package.Native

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
    (prepared : r.prepare = .ok (graph,l)) (needs : Mask.required graph)
    (emitted : Vive.Compiler.Package.render r = .ok product) :
    ∃ q, graph.procedure r.roots.head!.1 = .ok q ∧ Enclosed (l.toModule.symbol q.decl.name) product.code := by
  unfold Vive.Compiler.Package.render at emitted
  obtain ⟨_,found,emitted⟩ := Result.bind_ok emitted
  cases Except.ok.inj (found.symm.trans prepared)
  obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
  unfold Vive.Compiler.Package.renderUnit at emitted
  simp only [host,needs,if_true,pure_bind] at emitted
  split at emitted
  all_goals
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨q,selected,emitted⟩ := Result.bind_ok emitted
    obtain ⟨w,built,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,rendered,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,last⟩ := Result.bind_ok emitted
    cases last
    refine ⟨q,selected,(host_issued built).context (definition_in_unit _ ?_)⟩
    exact Exports.wrapper_included _ rendered _ (List.mem_cons_self ..)

end ViveProofs.Protocols.Native
