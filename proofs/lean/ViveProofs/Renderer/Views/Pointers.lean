-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Aliases
import Vive.Core.Reference.Library.Bytes.Access.Model

/-! Match the C array object and element offset to a Reference
    descriptor. A null pointer represents an empty operand. -/
namespace ViveProofs.Renderer.Views
open Vive.Core.Reference
open Vive.C.Views (Heap Location Descriptor)
open Library.Bytes (byte write)
open Interleaving (valid)

structure Encodes (d : Descriptor) (v : ByteView) : Prop where
  length : d.len.toNat = v.length
  external : v.external
  location : d.data = some ⟨v.region.stored?.get external,v.start⟩ ∨ d.data = none ∧ v.length = 0

/-- An empty view may carry a null pointer with no live allocation. -/
abbrev Backed := Library.Bytes.Backed

variable {d : Descriptor} {v u : ByteView} {i n : UInt64} {m : Memory}

theorem Backed.live (backed : Backed m v) (hit : i.toNat < v.length) : valid m v :=
  backed.nonempty hit

theorem Encodes.stored (same : Encodes d v) : ∃ r start n, v = ⟨.stored r,start,n⟩ := by
  obtain ⟨reg,a,b⟩ := v
  cases reg
  · exact ⟨_,_,_,rfl⟩
  · cases same.external

theorem Encodes.distinct (a : Encodes d v) (b : Encodes e u) (ne : v.region ≠ u.region) :
    v.region.stored?.get a.external ≠ u.region.stored?.get b.external :=
  fun eq => ne ((ByteRegion.stored_get _ _).symm.trans ((congrArg ByteRegion.stored eq).trans (ByteRegion.stored_get _ _)))

def position (v : ByteView) (i : UInt64) (external : v.external) : Location :=
  ⟨v.region.stored?.get external,v.start+i.toNat⟩

theorem Encodes.position (same : Encodes d v) (hit : i.toNat < v.length) :
    d.at? i = some (position v i same.external) := by
  rcases same.location with ptr|empty
  · rw [Descriptor.at?,ptr]; rfl
  · omega

theorem Encodes.live (same : Encodes d v) (backed : valid m v) (hit : i.toNat < v.length) :
    (Views.position v i same.external).live m.regions := by
  obtain ⟨_,_,_,rfl⟩ := same.stored
  exact ⟨backed.1,Nat.lt_of_lt_of_le (Nat.add_lt_add_left hit _) backed.2.1⟩

theorem Encodes.read (same : Encodes d v) (backed : valid m v) (hit : i.toNat < v.length) :
    d.load? m.regions i = some (byte m v i.toNat) := by
  rw [Descriptor.load?,same.position hit,Option.some_bind,Location.load?,if_pos (same.live backed hit)]
  obtain ⟨_,_,_,rfl⟩ := same.stored
  rfl

theorem Encodes.store (same : Encodes d v) (backed : valid m v) (hit : i.toNat < v.length) (b : UInt8) :
    d.store? m.regions i b = some (write m v i.toNat b).regions := by
  rw [Descriptor.store?,same.position hit,Option.some_bind,Location.store?,if_pos (same.live backed hit)]
  have eq : Vive.Core.CopyBytes.writeBytes m.regions[v.region]! (v.start+i.toNat)
      (fun k => (b.toUInt64 >>> (Vive.Core.ByteLayout.u8.shiftAt k).toUInt64).toUInt8) 1 =
      m.regions[v.region]!.set! (v.start+i.toNat) b := by
    change m.regions[v.region]!.set! (v.start+i.toNat) (b.toUInt64 >>> 0).toUInt8 = _
    simp
  simp only [write,Vive.Core.RepeatedStores.writeField,ByteRegion.modify]
  rw [show Vive.Core.ByteLayout.u8.bytes = 1 from rfl,eq]
  obtain ⟨_,_,_,rfl⟩ := same.stored
  rfl

/-- The guarded pointer adjustment and the Reference window select
    the same bytes, including the unchanged pointer at an empty end. -/
theorem Encodes.child (same : Encodes d v) (backed : valid m v) (given : v.window i.toNat n.toNat = some u) :
    ∃ c, d.child? m.regions i n = some c ∧ Encodes c u ∧ valid m u := by
  simp only [ByteView.window,Nat.mul_one] at given
  split at given
  · contradiction
  rename_i inside
  cases given
  by_cases zero : n = 0
  · subst n
    simp only [Descriptor.child?,UInt64.toNat_zero,beq_self_eq_true,↓reduceIte]
    refine ⟨_,rfl,⟨rfl,same.external,?_⟩,backed.1,?_,backed.2.2⟩
    · rcases same.location with ptr|null
      · exact .inl ptr
      · exact .inr ⟨null.1,rfl⟩
    · have := backed.2.1
      change v.start + 0 ≤ m.regions[v.region]!.size
      omega
  · have nz : n.toNat ≠ 0 := by simpa [←UInt64.toNat_inj] using zero
    have hit : i.toNat < v.length := by omega
    have place := same.position hit
    have room := same.live backed hit
    have req : (Views.position v i same.external).region < m.regions.size ∧
        (Views.position v i same.external).offset ≤ m.regions[(Views.position v i same.external).region]!.size := ⟨room.1,Nat.le_of_lt room.2⟩
    simp only [beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,↓reduceIte]
    refine ⟨⟨some (Views.position v i same.external),n⟩,?_,⟨rfl,same.external,.inl rfl⟩,backed.1,?_,backed.2.2⟩
    · simp only [Descriptor.child?,zero,↓reduceIte,place,bind,Option.bind,req,decide_true,guard]; rfl
    · have := backed.2.1
      change v.start + i.toNat + n.toNat ≤ m.regions[v.region]!.size
      omega

end ViveProofs.Renderer.Views
