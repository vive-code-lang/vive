-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Normal

namespace Vive.Core.Reference.ObjectCodec
open Interleaving.Objects (MemberByte)
variable {s : ObjectShape}

theorem member_part (byte : MemberByte pos s off) (many : composite s) :
    ∃ c k, (c,k) ∈ parts s ∧ MemberByte pos c (off+k) := by
  cases byte with
  | scalar => contradiction
  | @item i n child _ room active =>
    have nz : 0 < child.layout.size := by have := active.inside; omega
    have valid : i < n := by
      rw [ObjectShape.layout] at room
      exact Nat.le_of_mul_le_mul_right room nz
    exact ⟨_, _, List.mem_map.mpr ⟨i,List.mem_range.mpr valid,rfl⟩, active⟩
  | field hit _ child =>
    rw [product_parts]
    exact ⟨_, _, List.mem_map.mpr ⟨_,hit,rfl⟩, child⟩

private theorem exists_item {ps : List α} {xs : List β} (size : xs.length = ps.length) (seen : p ∈ ps) :
    ∃ x, (p,x) ∈ ps.zip xs := by
  obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem seen
  have more : i < (ps.zip xs).length := by simpa [size] using bound
  have h := List.getElem_mem more
  rw [List.getElem_zip] at h
  exact ⟨_,h⟩

/-- Any two stores of one value agree on every scalar member byte. -/
theorem Image.agrees {a b : ByteArray} (x : Image Pattern (fetch a) s off v)
    (y : Image Pattern (fetch b) s off v) (seen : MemberByte pos s off) : a.data[pos]? = b.data[pos]? := by
  induction x with
  | @scalar ty v bits off l xs =>
    cases y with
    | fields many => contradiction
    | scalar r ys =>
      cases Option.some.inj (l.raw.symm.trans r.raw)
      have room := seen.inside
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le room.1
      exact (xs j (by omega)).trans (ys j (by omega)).symm
  | @fields s vals off many size xs ih =>
    cases y with
    | scalar => contradiction
    | fields _ _ ys =>
      obtain ⟨c,k,has,hit⟩ := member_part seen many
      obtain ⟨v,pair⟩ := exists_item size has
      exact ih c k v pair (ys c k v pair) hit

theorem bytesEqual {a b : ByteArray} (same : ∀ i : Nat, a.data[i]? = b.data[i]?) : a = b := by
  have eq : a.data.toList = b.data.toList := List.ext_getElem? (by simpa using same)
  cases a; cases b
  cases Array.toList_inj.mp eq
  rfl

/-- The member bytes and preservation of all other positions uniquely
    determine the entire array returned by the store operation. -/
theorem Update.unique (h : Update Pattern s off v data a) (k : Update Pattern s off v data b) : a = b := by
  apply bytesEqual
  intro i
  by_cases hit : MemberByte i s off
  · exact h.image.agrees k.image hit
  · exact (h.frame i hit).trans (k.frame i hit).symm

theorem encode_iff (ok : aligned s) (item : Writable s v) (fit : off+s.layout.size ≤ data.size) :
    writeObject s data off v = result ↔ Update Pattern s off v data result :=
  ⟨fun eq => eq ▸ pattern_write ok item fit, (pattern_write ok item fit).unique⟩

end Vive.Core.Reference.ObjectCodec
