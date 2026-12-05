-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Addresses
import Vive.Core.Native.ObjectC.Selection

namespace Vive.Core.Native.ObjectC
open C.Objects (View)
open Reference
variable {v : View} {b o n : UInt64} {l : ObjectShape.Layout}

/-- The reference window test with the alignment origin exposed.
    A region-relative test has origin zero. -/
def opened (origin : Nat) (v : ByteView) (off count : Nat) (l : ObjectShape.Layout) : Option ByteView :=
  if off + count*l.size > v.length then none
  else if count = 0 then some {v with length := 0}
  else if (origin + v.start + off) % l.alignment = 0 then some ⟨v.region,v.start+off,count⟩
  else none

theorem limits (len o n : UInt64) (nonempty : 0 < w) (small : w < 2^64) :
    (o > len || n > (len-o)/w.toUInt64) = decide (o.toNat+n.toNat*w > len.toNat) := by
  by_cases beyond : o > len
  · have : len.toNat < o.toNat := UInt64.lt_iff_toNat_lt.mp beyond
    simp [beyond,show o.toNat+n.toNat*w > len.toNat by omega]
  · have h : o ≤ len := UInt64.le_iff_toNat_le.mpr (by rw [GT.gt,UInt64.lt_iff_toNat_lt] at beyond; omega)
    have same : n ≤ (len-o)/w.toUInt64 ↔ o.toNat+n.toNat*w ≤ len.toNat := by
      rw [UInt64.le_iff_toNat_le,UInt64.toNat_div,UInt64.toNat_sub_of_le _ _ h,narrow small,Nat.le_div_iff_mul_le nonempty]
      have := UInt64.le_iff_toNat_le.mp h
      omega
    have ok : n > (len-o)/w.toUInt64 ↔ o.toNat+n.toNat*w > len.toNat := by
      rw [UInt64.le_iff_toNat_le] at same
      rw [GT.gt,UInt64.lt_iff_toNat_lt]
      omega
    simp [beyond,ok]

theorem add_exact (x y : UInt64) (bound : x.toNat+y.toNat < 2^64) :
    (x+y).toNat = x.toNat+y.toNat := by rw [UInt64.toNat_add,Nat.mod_eq_of_lt bound]

private theorem nonzero {x : UInt64} : x ≠ 0 ↔ x.toNat ≠ 0 :=
  not_congr (UInt64.toNat_inj (a := x) (b := 0)).symm

/-- C tests the absolute address. This characterizes the result for
    every base, including a misaligned foreign allocation. -/
theorem absolute (geo : Geometric l) (span : b.toNat+v.start.toNat+v.length.toNat ≤ 2^64) :
    (v.window b o n l.size l.alignment).map logical = opened b.toNat (logical v) o.toNat n.toNat l := by
  obtain ⟨pos,w,_,a⟩ := geo
  simp only [View.window,limits _ _ _ pos w,opened,logical]
  by_cases out : o.toNat+n.toNat*l.size > v.length.toNat
  · simp [out]
  by_cases empty : n = 0
  · subst n
    have bound : ¬(o.toNat > v.length.toNat) := by simpa using out
    simp [bound,logical]
  have npos := nonzero.mp empty
  have bytes := Nat.mul_pos (show 0 < n.toNat by omega) pos
  have sub : (v.start+o).toNat = v.start.toNat+o.toNat := add_exact _ _ (by omega)
  have head : (b+v.start).toNat = b.toNat+v.start.toNat := add_exact _ _ (by omega)
  have tail : (b+v.start+o).toNat = b.toNat+v.start.toNat+o.toNat := by
    rw [add_exact _ _ (by rw [head]; omega),head]
  have eq : (b+v.start+o) % l.alignment.toUInt64 = 0 ↔ (b.toNat+v.start.toNat+o.toNat)%l.alignment = 0 := by
    rw [←UInt64.toNat_inj,UInt64.toNat_mod,tail,narrow a]; rfl
  by_cases aligned : (b.toNat+v.start.toNat+o.toNat)%l.alignment = 0
  · simp [out,empty,npos,aligned,eq.mpr aligned,sub,logical]
  · simp [out,empty,npos,aligned,mt eq.mp aligned]

theorem relative {b : Nat} (h : b % l.alignment = 0) (v : ByteView) :
    opened b v off count l = opened 0 v off count l := by
  have eq : (b+v.start+off)%l.alignment = (0+v.start+off)%l.alignment := by
    rw [Nat.add_assoc,←Nat.mod_add_mod b,h,Nat.add_assoc]
  simp only [opened,eq]

/-- Reference success selects the same descriptor as the C literal,
    including the retained pointer on an empty window. -/
theorem equivalent (geo : Geometric l) (span : b.toNat+v.start.toNat+v.length.toNat ≤ 2^64)
    (base : b.toNat % l.alignment = 0) :
    (v.window b o n l.size l.alignment).map logical = opened 0 (logical v) o.toNat n.toNat l := by
  rw [absolute geo span,relative base]

/-- A typed parent counts complete elements. No representation is inspected. -/
def narrowed (v : ByteView) (off count width : Nat) : Option ByteView :=
  if off + count > v.length then none
  else some {v with start := if count == 0 then v.start else v.start + off * width, length := count}

theorem elements (width : 0 < w) (span : b.toNat+v.start.toNat+v.length.toNat*w ≤ 2^64) :
    (v.opening b o n w a .same).map logical = narrowed (logical v) o.toNat n.toNat w := by
  have bound : (o > v.length || n > v.length - o) = decide (o.toNat + n.toNat > v.length.toNat) := by
    simpa using limits v.length o n (w := 1) (by decide) (by decide)
  simp only [View.opening,reduceCtorEq,false_and,↓reduceIte,bound,narrowed,logical]
  by_cases out : o.toNat+n.toNat > v.length.toNat
  · simp [out]
  by_cases empty : n = 0
  · subst n
    have fit : ¬o.toNat > v.length.toNat := by simpa using out
    simp [fit,logical]
  have nz := nonzero.mp empty
  have less := Nat.mul_lt_mul_of_pos_right (show o.toNat < v.length.toNat by omega) width
  have offset := position (v := v) (i := o) (w := w) (by omega)
  simp [out,empty,nz,logical,offset]

/-- The extra guard is the exact representability test for a byte length. -/
theorem octets (width : 0 < w) (small : w < 2^64) (span : b.toNat+v.start.toNat+v.length.toNat*w ≤ 2^64) :
    (v.opening b o n w a .toBytes).map logical =
      if n.toNat*w ≥ 2^64 then none
      else (narrowed (logical v) o.toNat n.toNat w).map fun child => {child with length := n.toNat*w} := by
  rw [← elements (b:=b) (a:=a) width span]
  have limit : n > (2^64-1 : Nat).toUInt64 / w.toUInt64 ↔ n.toNat*w ≥ 2^64 := by
    rw [GT.gt,UInt64.lt_iff_toNat_lt,UInt64.toNat_div,narrow small,Nat.div_lt_iff_lt_mul width]
    change 2^64-1 < n.toNat*w ↔ _
    omega
  simp only [View.opening,limit,reduceCtorEq,false_and,true_and,↓reduceIte]
  by_cases large : n.toNat*w ≥ 2^64
  · simp only [large,if_true,ite_self]; rfl
  have bound : n.toNat*w < 2^64 := by omega
  have length : (n * w.toUInt64).toNat = n.toNat*w := by
    rw [UInt64.toNat_mul,narrow small,Nat.mod_eq_of_lt bound]
  simp only [large,if_false]
  split <;> simp [logical,length]

end Vive.Core.Native.ObjectC
