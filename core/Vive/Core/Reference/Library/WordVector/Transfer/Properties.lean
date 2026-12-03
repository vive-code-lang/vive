-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Transfer.Model

/-! Append joins the original lists, split partitions one list at the
    requested position, and both publish owners satisfying the same
    representation invariant as their inputs. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Transfer
open Adapter

namespace Request
variable {q : Operation} {r : Request q}

theorem no_source (h : r.ok = false) : r.remainder = r.source := by
  unfold ok at h
  unfold remainder
  by_cases a : r.ready <;> simp_all

theorem sourceValid (r : Request q) : r.remainder.Valid ∧ r.remainder.cap = r.source.cap := by
  unfold remainder kept
  split
  · exact ⟨r.valid.front _,rfl⟩
  · exact ⟨r.valid,rfl⟩

private theorem done (h : r.ok) (go : r.ready) :
    r.joined.Valid ∧ r.remainder = r.kept ∧ r.joined.items.toList = r.dest.items.toList ++ r.tail := by
  have can : r.acquire.ok := by simpa [ok,go] using h
  obtain ⟨valid,same,spare⟩ := available r can
  simp only [joined,remainder,moved,go,can,↓reduceIte]
  exact ⟨valid.extend _ spare,rfl,by rw [Buffer.extend_items,same]⟩

theorem append_empty {r : Request .append} (z : r.source.len = 0) :
    r.ok ∧ r.remainder = r.source ∧ r.joined = r.dest ∧ r.final = r.mem := by
  simp [ok,ready,remainder,joined,final,z]

theorem append {r : Request .append} (h : r.ok) :
    r.joined.Valid ∧ r.remainder = Buffer.empty r.source.cap ∧
      r.joined.items.toList = r.dest.items.toList ++ r.source.items.toList := by
  by_cases z : r.source.len = 0
  · obtain ⟨_,same,dst,_⟩ := append_empty z
    rw [same,dst]
    have zero : r.source = Buffer.empty r.source.cap := by
      simpa using (Buffer.front_large (show r.source.len ≤ 0 by omega)).symm
    refine ⟨r.destValid,zero,?_⟩
    have e : r.source.items = #[] := Array.size_eq_zero_iff.mp z
    simp [e]
  · obtain ⟨a,b,c⟩ := done h (by simp [ready,z])
    simpa [kept,tail,index] using And.intro a (And.intro b c)

theorem append_refused {r : Request .append} (h : r.ok = false) :
    r.joined = r.dest ∧ r.remainder = r.source ∧ r.final.held = r.mem.held := by
  have ready_ : r.ready := by by_cases x : r.ready <;> simp_all [ok]
  have notOk : r.acquire.ok = false := by simpa [ok,ready_] using h
  obtain ⟨same,held⟩ := (Capacity.Operation.reserve.preserves r.reserve).refusal notOk
  simp only [joined,final,ready_,notOk,Bool.false_eq_true,↓reduceIte]
  exact ⟨same,no_source h,held⟩

theorem splitOff {r : Request .splitOff} (h : r.ok) :
    let cut := r.index.toNat
    let xs := r.source.items.toList
    cut ≤ r.source.len ∧ r.returned = some r.joined ∧
    r.remainder.items.toList = xs.take cut ∧ r.joined.Valid ∧
    r.joined.items.toList = xs.drop cut ∧ r.joined.cap = r.source.len-cut := by
  have go : r.ready := by by_cases x : r.ready <;> simp_all [ok]
  have can : r.acquire.ok := by simpa [ok,go] using h
  obtain ⟨a,b,c⟩ := done h go
  refine ⟨within r go,by simp [returned,h],by rw [b]; rfl,a,c,?_⟩
  simp only [joined,go,can,↓reduceIte]; rfl

theorem split_invalid {r : Request .splitOff} (bad : r.index.toNat > r.source.len) :
    r.remainder = r.source ∧ r.returned = none ∧ r.final = r.mem := by
  simp [remainder,returned,ok,final,ready,Nat.not_le.mpr bad]

theorem split_end {r : Request .splitOff} (at_ : r.index.toNat = r.source.len) :
    r.remainder = r.source ∧ r.returned = some (Buffer.empty 0) ∧ r.final = r.mem := by
  have go : r.ready := by simp [ready,at_]
  have z : r.units = 0 := by simp [units,at_]
  have alloc : r.acquire = ⟨true,Buffer.empty 0,r.mem⟩ := by simp [acquire,allocate,fresh,z,Reference.request]
  have rest : r.tail = [] := List.length_eq_zero_iff.mp ((length r).trans z)
  simp [remainder,returned,ok,joined,final,kept,moved,go,alloc,rest,at_]
end Request

end Transfer

end Vive.Core.Reference.Library.WordVector
