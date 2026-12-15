-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Arguments
import ViveProofs.Diagnostics.SourceRows.Origin
import Std.Data.TreeMap.Lemmas

/-! Call elaboration inserts only invocation operations in the resolver’s prepared-call table. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core

inductive IsCall : Op → Prop where
  | call : IsCall (.call name types actuals windows)

def CallsOnly (calls : Std.TreeMap Nat (Op × Check.Continuation)) :=
  ∀ (pc : Nat) item, calls[pc]? = some item → IsCall item.1

theorem CallsOnly.empty : CallsOnly {} := by
  intro i item hit
  simp at hit

theorem CallsOnly.insert (known : CallsOnly table) (call : IsCall op) : CallsOnly (table.insert idx (op,edge)) := by
  intro n item hit
  by_cases same : idx = n
  · subst n
    simp at hit
    subst item
    exact call
  · exact known _ item (by simpa [Std.TreeMap.getElem?_insert,same,Ne.symm same] using hit)

theorem resolvedCall {tokens : List String}
    (run : Check.resolveCall program methods (.ofProc d) callee types args tokens = .ok op) : IsCall op := by
  unfold Check.resolveCall at run
  repeat' first
    | cases Except.ok.inj run; exact .call
    | obtain ⟨_,_,run⟩ := Result.bind_ok run
    | simp only [pure_bind] at run
    | split at run
    | contradiction

end ViveProofs.Diagnostics.SourceRows
