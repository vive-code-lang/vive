-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Assembly.Requests

/-! The reference assembly policy preserves the exact result of the compiler’s call-frame solver. -/
namespace ViveProofs.Execution.Assembly
open Vive.Core Vive.Core.Typing
open ViveProofs.Typing.Producer

open CallFrame (drain checks discovery parents formal)
open Vive.Analysis.Reachable (reachableFromRoots_exact)

private theorem drain_eq {a b : CallFrame.Bodies} :
    (∀ k ∈ initial, a k.1 = b k.1) → drain a back initial pending queued = drain b back initial pending queued := by
  fun_induction drain a back initial pending queued
  · intro _
    rw [drain,drain]
  · rename_i p seen k ks bad rest ih
    intro same
    have fail : k ∈ p ∧ checks b p k = false := by simpa only [checks,same _ bad.1] using bad
    conv => lhs; rw [drain,dif_pos bad]
    conv => rhs; rw [drain,dif_pos fail]
    exact ih (fun _ yes => same _ (Std.HashSet.mem_erase.mp yes).2)
  · rename_i p seen k ks ok ih
    intro same
    have next : ¬ (k ∈ p ∧ checks b p k = false) := by
      rintro ⟨mem,no⟩
      exact ok ⟨mem,by rwa [checks,same _ mem]⟩
    conv => lhs; rw [drain,dif_neg ok]
    conv => rhs; rw [drain,dif_neg next]
    exact ih same

theorem plan (run : lowerKeys p name = .ok g) : CallFrame.infer g = CallFrame.infer g.declineAssembly := by
  let roots := g.procs.flatMap fun q => CallFrame.demands q.code
  obtain ⟨work,done⟩ := CallFrame.discovered g roots
  have walk (xs) : discovery (CallFrame.bodies g.declineAssembly) xs = discovery (CallFrame.bodies g) xs := by
    simp only [discovery,←children]
  have schedule (xs) : parents (CallFrame.bodies g.declineAssembly) xs = parents (CallFrame.bodies g) xs := by
    simp only [parents,←children]
  simp only [CallFrame.infer,demands (lowered_opaque run)]
  change CallFrame.inferFrom _ roots = CallFrame.inferFrom _ roots
  simp only [CallFrame.inferFrom,CallFrame.discoveryIndex_eq,walk,schedule,done,Except.toOption,Option.getD_some]
  split <;> try rfl
  apply drain_eq
  intro k member
  simp only [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem] at member
  obtain ⟨key,hit,found⟩ := List.mem_flatMap.mp member
  have seen := ((reachableFromRoots_exact done).2.1 key).mp hit
  have eq := requested_body run seen
  rcases (by simpa [CallFrame.exits] using found : k = (key.1,key.2,true) ∨ k = (key.1,key.2,false)) with rfl|rfl <;> exact eq

end ViveProofs.Execution.Assembly
