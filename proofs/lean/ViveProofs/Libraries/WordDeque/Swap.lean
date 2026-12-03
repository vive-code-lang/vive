-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Swap.Reader

/-! S-LIBRARY-040/041. Swap validates both indices, and swap-removal
    moves the chosen endpoint into the gap and preserves its capacity. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def swapContract (q : Swap.Operation) : Contract where
  parameters := [(.edit,collection.resource),(.value,named "Count")] ++ if q = .swap then [(.value,named "Count")] else []
  result := if q = .swap then .result (named "Done") (named "Refused") else .result (named "Value") (named "Empty")

abbrev SwapCertificate (s : Supplied.Snapshot) (root : String) (q : Swap.Operation) :=
  collection.Implementation s root (swapContract q) (fun p proc => Swap.Certificate p proc q)

def inspectSwap (t : Supplied.Translation s root) (q : Swap.Operation) : Result (SwapCertificate s root q) :=
  collection.inspect t q.name (swapContract q) (fun p proc => Swap.certify? p proc q)

def certifySwap (s : Supplied.Snapshot) (root : String) (q : Swap.Operation) :
    Result (SwapCertificate s root q) := do inspectSwap (← Supplied.certify s root) q


theorem SwapCertificate.exchange (c : SwapCertificate s root q) (r : Request) :
    let v := q.output r
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false q.arity) r.mem true
      (r.output q.arity (some v.owner) (q.observed r)) r.mem ∧ v.Valid ∧ v.cap = r.deq.cap :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),q.valid r⟩

theorem SwapCertificate.refusal (c : SwapCertificate s root q) (r : Request) (bad : ¬ q.eligible r) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false q.arity) r.mem true
      (r.output q.arity (some r.deq.owner) none) r.mem := by
  simpa [Swap.Operation.output,Swap.Operation.observed,bad] using (c.exchange r).1

theorem SwapCertificate.swap (c : SwapCertificate s root .swap) (r : Request)
    (a : r.a.toNat < r.deq.len) (b : r.b.toNat < r.deq.len) :
    let i := r.a.toNat
    let j := r.b.toNat
    let v := r.deq.swap i j
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false .two) r.mem true
      (r.output .two (some v.owner) (some 0)) r.mem ∧
      v.Valid ∧ v.len = r.deq.len ∧ v.head = r.deq.head ∧ v.cap = r.deq.cap ∧
      ∀ k, v.items[k]? = if j = k then some (r.deq.get i) else if i = k then some (r.deq.get j) else r.deq.items[k]? := by
  have h : Swap.Operation.swap.eligible r := ⟨a,fun _ => b⟩
  obtain ⟨run,_,_⟩ := c.exchange r
  rw [Swap.Operation.output,Swap.Operation.observed,if_pos h,if_pos h] at run
  exact ⟨run,r.valid.swap ..,Ring.swap_len ..,rfl,rfl,Ring.swapped a b⟩

theorem SwapCertificate.remove (c : SwapCertificate s root (.remove side)) (r : Request) (a : r.a.toNat < r.deq.len) :
    let i := r.a.toNat
    let v := r.deq.swapRemove side i
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false .one) r.mem true
      (r.output .one (some v.owner) (some (r.deq.get i))) r.mem ∧
      v.Valid ∧ v.cap = r.deq.cap ∧ v.len = r.deq.len-1 ∧
      v = (r.deq.swap i (r.deq.endIndex side)).pop side := by
  have h : (Swap.Operation.remove side).eligible r := ⟨a,by simp⟩
  obtain ⟨run,valid,cap⟩ := c.exchange r
  simp only [Swap.Operation.output,Swap.Operation.observed,h,↓reduceIte] at run valid cap
  exact ⟨run,valid,cap,by simp [Ring.swapRemove],by simp [Ring.swapRemove,Ring.pop,show r.deq.len ≠ 0 by omega]⟩

end ViveProofs.Libraries.WordDeque
