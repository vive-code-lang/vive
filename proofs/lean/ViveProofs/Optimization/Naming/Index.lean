-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Builder

/-! Each instruction has a block head in the graph layout. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
abbrev Preds := Array (List Edge)
theorem foldInvariant {P : Nat → α → Prop} (step : (i : Nat) → i < n → α → α)
    (base : P 0 start) (next : ∀ i h s, P i s → P (i+1) (step i h s)) :
    P n (n.fold step start) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Nat.fold_succ]
    exact next _ _ _ (ih _ (fun i _ => next i _))

theorem inline_before (h : inlineBefore code preds pc = some k) :
    k+1=pc ∧ preds[pc]! = [.from k .success] := by
  unfold inlineBefore at h
  split at h <;> try contradiction
  rename_i prev eq
  split at h <;> try contradiction
  rename_i same
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases Option.some.inj h
  exact ⟨by simpa using same,eq⟩

def Segment (code : Array Vive.Core.Instr) (preds : Preds) (head pc : Nat) :=
  head ≤ pc ∧ ∀ k, head ≤ k → k < pc → inlineBefore code preds (k+1) = some k

theorem Segment.empty (pc : Nat) : Segment code preds pc pc := ⟨by omega,by omega⟩

theorem Segment.push (seg : Segment code preds head prev) (next : inlineBefore code preds pc = some prev) :
    Segment code preds head pc := by
  have eq := (inline_before next).1
  refine ⟨by have := seg.1; omega,?_⟩
  intro k lo hi
  by_cases lt : k < prev
  · exact seg.2 k lo lt
  have last : k = prev := by omega
  rwa [last,eq]

private def Layout (code : Array Vive.Core.Instr) (preds : Preds) (n : Nat) (hs : Array Nat) :=
  hs.size = n ∧ ∀ pc < n, Segment code preds hs[pc]! pc

theorem heads (code : Array Vive.Core.Instr) (preds : Preds) :
    (blockHeads code preds).size = code.size ∧ ∀ pc < code.size, Segment code preds (blockHeads code preds)[pc]! pc := by
  unfold blockHeads
  apply foldInvariant (P:=Layout code preds)
  · simp [Layout]
  · intro pc _ hs ⟨size,old⟩
    refine ⟨by simp [size],fun k lt => ?_⟩
    by_cases here : k = pc
    · subst k
      simp only [getElem!_def,Array.getElem?_push,size,↓reduceIte]
      cases hit : inlineBefore code preds pc with
      | none => exact Segment.empty pc
      | some prev => simpa only [getElem!_def] using (old prev (by have := (inline_before hit).1;omega)).push hit
    have earlier : k < pc := by omega
    simpa [getElem!_def,Array.getElem?_push,size,earlier,here] using old k earlier

end ViveProofs.Optimization.Naming
