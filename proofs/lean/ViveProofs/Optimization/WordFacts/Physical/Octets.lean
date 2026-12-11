-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Slots
import Vive.Core.CopyBytes.Fields
import Vive.Core.Reference.Primitive.Eval

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference

private theorem collect {f : Nat → UInt64 → Result (ForInStep UInt64)} (done : forIn (xs : List Nat) start f = .ok result)
    (base : start ≤ cap) (each : ∀ i ∈ xs, ∀ s move, s ≤ cap → f i s = .ok move → ∃ out, move = .yield out ∧ out ≤ cap) :
    result ≤ cap := by
  induction xs generalizing start with
  | nil => cases done; exact base
  | cons i is ih =>
    rw [List.forIn_cons] at done
    obtain ⟨_,head,rest⟩ := Result.bind_ok done
    obtain ⟨next,rfl,ok⟩ := each i (.head _) _ _ base head
    exact ih rest ok (fun j m => each j (.tail _ m))

theorem octet_bound (raw : runOp policy s m (.octetLoad dst src a l) = .ok out)
    (ok : out.ok) (hit : Has out.slots dst x) : x ≤ l.maxValue := by
  obtain ⟨source,_,run⟩ := Result.bind_ok raw
  cases source <;> try contradiction
  obtain ⟨index,_,rest⟩ := Result.bind_ok run
  dsimp only at rest
  split at rest
  · cases rest; contradiction
  simp only [pure_bind] at rest
  obtain ⟨word,lanes,done⟩ := Result.bind_ok rest
  cases done
  rw [written hit]
  rw [Std.Range.forIn_eq_forIn_range'] at lanes
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,←List.range_eq_range'] at lanes
  refine collect lanes UInt64.zero_le ?_
  intro i member val move fits got
  split at got <;> try contradiction
  cases got
  exact ⟨_,rfl,l.insert_fits _ _ (List.mem_range.mp member) fits⟩

theorem byte_bound (raw : runOp policy s m (.byteLoad dst src a l) = .ok out)
    (ok : out.ok) (hit : Has out.slots dst x) : x ≤ l.maxValue := by
  obtain ⟨view,_,run⟩ := Result.bind_ok raw
  obtain ⟨index,_,rest⟩ := Result.bind_ok run
  dsimp only at rest
  split at rest <;> cases rest
  · contradiction
  · rw [written hit]; exact CopyBytes.value_fits ..

end ViveProofs.Optimization.WordFacts.Physical
