-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteFields
import ViveProofs.CoreSyntax.Physical.Bytes.Layouts

/-! Byte fields occupy nonempty half-open intervals. Adjacent
    endpoints are disjoint, and fits are tested in natural numbers. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteField ByteLayout)

def start (f : ByteField) := f.offset.toNat
def stop (f : ByteField) := f.offset.toNat + f.layout.bytes

def Fits (size : UInt64) (f : ByteField) := f.name ≠ "extent" ∧ stop f ≤ size.toNat

def Separate (a b : ByteField) :=
  a.name ≠ b.name ∧ (stop a ≤ start b ∨ stop b ≤ start a)

def Occupies (f : ByteField) (i : Nat) := start f ≤ i ∧ i < stop f

theorem Fits.within (fits : Fits size f) (inside : Occupies f i) : i < size.toNat :=
  Nat.lt_of_lt_of_le inside.2 fits.2

theorem first_byte (f : ByteField) : Occupies f (start f) :=
  ⟨Nat.le_refl _,by unfold stop start; have := (layout_width f.layout).1; omega⟩

theorem Separate.symm (h : Separate a b) : Separate b a := ⟨Ne.symm h.1,h.2.symm⟩

theorem Separate.disjoint (h : Separate a b) (inside : Occupies a i) : ¬Occupies b i := by
  obtain ⟨_,order⟩ := h
  unfold Occupies at *
  omega

def limit (f : ByteField) (size : UInt64) := (f.layout.literalEnd? f.offset).filter (· ≤ size)
def conflict (earlier : ByteField) (offset end_ : UInt64) :=
  earlier.offset < end_ && offset.toNat < earlier.offset.toNat + earlier.layout.bytes

theorem limit_iff : limit f size = some end_ ↔ stop f = end_.toNat ∧ stop f ≤ size.toNat := by
  simp only [limit,Option.filter_eq_some,Option.mem_def,decide_eq_true_eq,UInt64.le_iff_toNat_le,end_value,stop]
  omega

theorem conflict_iff (ends : stop f = end_.toNat) :
    conflict earlier f.offset end_ ≠ true ↔ stop earlier ≤ start f ∨ stop f ≤ start earlier := by
  simp only [conflict,ne_eq,Bool.and_eq_true,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,←ends]
  unfold start stop
  omega

theorem prior_iff {prev : List ByteField} {end_ : UInt64} (ends : stop f = end_.toNat) :
    prev.any (·.name == f.name) = false ∧ prev.find? (conflict · f.offset end_) = none ↔
      ∀ earlier ∈ prev, Separate earlier f := by
  simp only [List.any_eq_false,List.find?_eq_none,beq_iff_eq,conflict_iff ends,Separate]
  exact ⟨fun ⟨n,d⟩ e mem => ⟨n e mem,d e mem⟩,fun all => ⟨fun e m => (all e m).1,fun e m => (all e m).2⟩⟩

end ViveProofs.CoreSyntax.Physical.Bytes
