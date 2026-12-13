-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Scan.Plan

namespace Vive.Core.Reference.Library.Bytes.Scan

open Order UTF8
variable {s : Mode} {h : Stage s}

@[simp] theorem branch (x : Point h) (t) (a b : Tree R) :
    read x (.branch t a b) = if truth x t then read x a else read x b := rfl
theorem lt (x : Point h) (a b : Term) : truth x ⟨.lt,a,b⟩ ↔ (val x a).toNat < (val x b).toNat := by
  change decide (val x a < val x b) = true ↔ _; simp only [decide_eq_true_eq,UInt64.lt_iff_toNat_lt]
theorem le (x : Point h) (a b : Term) : truth x ⟨.le,a,b⟩ ↔ (val x a).toNat ≤ (val x b).toNat := by
  change decide (val x a ≤ val x b) = true ↔ _; simp only [decide_eq_true_eq,UInt64.le_iff_toNat_le]
theorem length (x : Point h) : (val x len).toNat = s.length x.r := UInt64.toNat_ofNat_of_lt' (s.sized x.r)
theorem cursor (x : Point h) : (val x pos).toNat = x.i := UInt64.toNat_ofNat_of_lt' x.sized
theorem address (x : Point h) (wide : 8≤s.length x.r) : (val x (offset b)).toNat = x.offset b := by
  cases b
  · exact cursor x
  · change (val x len-8).toNat = s.length x.r-8
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [length]; exact wide)),length]; rfl

theorem shorter {h : Stage .common} (x : Point h) : truth x ⟨.lt,.var (.length false),.var (.length true)⟩ ↔
    x.r.p.left.length < x.r.p.right.length := by
  rw [lt]
  change x.r.p.left.length.toUInt64.toNat<x.r.p.right.length.toUInt64.toNat ↔ _
  rw [UInt64.toNat_ofNat_of_lt' x.r.sized.1,UInt64.toNat_ofNat_of_lt' x.r.sized.2]
theorem sameByte {h : Stage .common} (x : Point h) : truth x ⟨.eq,.var (.byte false),.var (.byte true)⟩ ↔ x.r.p.a x.i=x.r.p.b x.i := by
  change ((x.r.p.a x.i).toUInt64 == (x.r.p.b x.i).toUInt64) = true ↔ _
  simp only [beq_iff_eq,←UInt64.toNat_inj,UInt8.toNat_toUInt64,UInt8.toNat_inj]
theorem sameWord (x : Point h) (inside : x.offset b+8≤s.length x.r) (safe : x.offset b≤s.stop x.r) :
    truth x ⟨.eq,changes s b,0⟩ ↔ x.offset b+8≤s.stop x.r := by
  cases s
  · exact beq_iff_eq.trans ((ASCII.wordClear ..).trans (ASCII.span inside safe))
  · exact beq_iff_eq.trans (PrefixLength.equalWord x.r.p inside safe)

theorem mismatch (x : Point h) (inside : x.offset b+8≤s.length x.r)
    (safe : x.offset b≤s.stop x.r) (hit : s.stop x.r<x.offset b+8) :
    (val x (Adapter.Formula.zeros .low (changes s b) >>> 3)).toNat=s.stop x.r-x.offset b := by
  cases s
  · exact (Endian.shifting (n:=3) (by decide) _).trans (ASCII.wordHit x.r _ inside safe hit)
  · exact (Endian.shifting (n:=3) (by decide) _).trans (PrefixLength.mismatch x.r.p inside safe hit)

theorem sameGroup (x : Point h) (inside : x.i+h.size≤s.length x.r) :
    truth x (clear s) ↔ x.i+h.size≤s.stop x.r := by
  cases s
  · exact beq_iff_eq.trans ((ASCII.foldClear x.r x.i h.words).trans (ASCII.span inside x.before))
  · have same : truth x (.mk .eq (.var .block) 1) ↔ Guard.same (PrefixLength.group x.r.p x.i h.size) := by
      change ((if Guard.same (PrefixLength.group x.r.p x.i h.size) then (1:UInt64) else 0)==1) = true ↔ _
      cases Guard.same (PrefixLength.group x.r.p x.i h.size) <;> decide
    exact same.trans (PrefixLength.equalGroup x.r.p inside x.before)

theorem ahead (x : Point h) : truth x first64 ↔ x.i<64 := by rw [first64,lt,cursor]; rfl
theorem small (x : Point h) : truth x short ↔ s.length x.r<8 := by rw [short,lt,length]; rfl
theorem active_ (x : Point h) : truth x active ↔ x.i<s.length x.r := by rw [active,lt,cursor,length]
theorem front_ (x : Point h) (wide : 8≤s.length x.r) : truth x front ↔ x.i<s.length x.r-8 := by
  rw [front,lt,cursor]
  change x.i<(val x (offset true)).toNat ↔ _
  rw [address x wide]; rfl
theorem size_ (x : Point h) : (val x (size h)).toNat = h.size := by cases s <;> cases h <;> rfl
theorem fits (x : Point h) : truth x (room h) ↔ x.i+h.size≤s.length x.r := by
  rw [room,le,size_]
  change h.size ≤ (val x len-val x pos).toNat ↔ _
  have ok : val x pos ≤ val x len := UInt64.le_iff_toNat_le.mpr (by rw [length,cursor]; exact x.le)
  rw [UInt64.toNat_sub_of_le _ _ ok,length,cursor]
  have := x.le
  omega

end Vive.Core.Reference.Library.Bytes.Scan
