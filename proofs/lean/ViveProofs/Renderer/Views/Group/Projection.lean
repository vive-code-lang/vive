-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Facts

/-! A child window shares the original array allocation. Its writable
    coordinates lie inside its parent. A zero-width child retains
    the parent pointer, including a null pointer. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Interleaving
open C.Views (Descriptor)
open Native.ViewC.Group (editable)
variable {v : ByteView} {d : Descriptor} {m : Memory} {i n : UInt64}

def projected (v : ByteView) (i n : UInt64) (stride : Nat := 1) :=
  {v with start := if n.toNat = 0 then v.start else v.start + i.toNat * stride, length := n.toNat}

private theorem decoded (enc : Encodes d v) (hit : contains d r j) : covers v r j := by
  obtain ⟨x,ptr,h,lo,hi⟩ := hit
  rcases enc.location with p | ⟨null,_⟩
  · cases Option.some.inj (p.symm.trans ptr)
    exact ⟨(ByteRegion.stored_get _ _).symm.trans h,lo,enc.length ▸ hi⟩
  · rw [null] at ptr; contradiction

def Within (a b : Addresses) := ∀ r i, a r i → b r i

theorem Within.refl : Within a a := fun _ _ h => h
theorem Within.trans (x : Within a b) (y : Within b c) : Within a c := fun r i h => y r i (x r i h)

private theorem nested (bound : i.toNat+n.toNat ≤ v.length) : Within (covers (projected v i n)) (covers v) := by
  rintro r j ⟨h,lo,hi⟩
  by_cases zero : n.toNat = 0 <;> simp [projected,zero] at lo hi <;> exact ⟨h,by omega,by omega⟩

theorem projected_view (enc : Encodes d v) (live : Backed m v) (bound : i.toNat+n.toNat ≤ v.length) :
    ∃ u, d.child? m.regions i n = some u ∧ Holds m (.byteView (projected v i n)) (.view u) ∧
      Within (contains u) (contains d) := by
  have make : v.window i.toNat n.toNat = some (projected v i n) := by simp [ByteView.window,projected,Nat.not_lt.mpr bound]
  rcases live with zero | live
  · have nil : n = 0 := by apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_zero]; omega
    have empty : d.len = 0 := by apply UInt64.toNat_inj.mp; simp [enc.length,zero]
    subst n
    have parent : projected v i 0 = v := by cases v; cases zero; simp [projected]
    rw [parent]
    exact ⟨d,by cases d; cases empty; simp [Descriptor.child?],.view enc (.inl zero),.refl⟩
  · obtain ⟨child,ok,same,backed⟩ := enc.child live make
    exact ⟨child,ok,.view same (.inr backed),fun r j h => encoded enc (nested bound r j (decoded same h))⟩

def Corresponds (m : Memory) (term : Option Reference.Value) (native : Option C.Views.Value) :=
  ∀ v, term = some v → ∃ u, native = some u ∧ Holds m v u

def Covered (rights : Addresses) (value : Option C.Views.Value) :=
  ∀ d, value = some (.view d) → Within (contains d) rights

theorem cell {k size : Nat} (ok : Storage size m s c homes) (bound : k < size) (shown : Present homes k) : Corresponds m s[k]! c[k]! := by
  have left : k < s.size := ok.inside bound
  have right : k < c.size := ok.physical_bound bound
  intro v live
  rw [getElem!_pos s k left] at live
  obtain ⟨u,found,held⟩ := ok.has (by rw [getElem?_pos s k left,live]) shown
  exact ⟨u,by simpa [getElem!_pos c k right,right] using found,held⟩

theorem covered (mode : editable vars k) (ptr : c[k]? = some value_) :
    Covered (footprint vars c) value_ := by
  rintro d rfl r i hit
  exact ⟨k,d,mode,ptr,hit⟩

end ViveProofs.Renderer.Views.Group
