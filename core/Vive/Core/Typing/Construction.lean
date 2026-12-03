-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Frame

/-! A fresh mutable position takes sole custody of its descriptor.
    Other live positions use distinct descriptors. -/
namespace Vive.Core.Typing

/-- After rebuilding a position, other outstanding loans of a mutable
    descriptor can only be the byte results declared on that descriptor. -/
theorem constructor_loans {slots : Frame} {slot : Nat → Slot}
    (allowed : ScopedRecords.canPackMutable (slots.setIfInBounds dst .vacant) slot dst root)
    (other : i ≠ dst) (present : slots[i]? = some value) (holds : value.retains root) :
    (slot dst).live ∧ (slot i).ty.isByteView ∧ (slot i).exactRoot? = some (slot root).name := by
  let cleared := slots.setIfInBounds dst .vacant
  have at_ : cleared[i]? = some value := by simpa [cleared,Ne.symm other] using present
  obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp at_
  have loan : SlotState.hasLoan cleared root := Array.any_eq_true.mpr ⟨i,bound,by rw [same]; exact holds⟩
  change ScopedRecords.canPackMutable cleared slot dst root at allowed
  simp only [ScopedRecords.canPackMutable,loan,Bool.not_true,Bool.false_or,Bool.and_eq_true] at allowed
  have used := ScopedRecords.covered_mutable_position allowed.2 bound (by rw [getElem!_pos cleared i bound,same]; exact holds)
  exact ⟨allowed.1,by simpa using used⟩

def SolePosition (g : Env) (f : Frame) (dst root : Nat) :=
  ∀ i, i ≠ dst → (g.ty i).scopeRoot? g.records = some .mutbytes →
    ∀ v, f[i]? = some v → v.retains root = false

theorem exclusive_constructor {g : Env} {f : Frame} (allowed : ScopedRecords.canPackMutable (f.setIfInBounds dst .vacant) g.slot dst root) :
    SolePosition g f dst root := by
  intro i other position v present
  apply Bool.eq_false_iff.mpr
  intro holds
  have loan := (constructor_loans allowed other present holds).2.1
  change (g.ty i).isByteView = true at loan
  cases ty : g.ty i <;> simp [ty,Ty.scopeRoot?,Ty.isByteView] at position loan

theorem inject_exclusive (checked : Obligations g f (.inject dst tag ids))
    (mutable_ : (g.ty dst).scopeRoot? g.records = some .mutbytes) (named : g.roots dst = some src) :
    SolePosition g (result g f (.inject dst tag ids) true) dst src.first := by
  rcases checked.2 (by simp [mutable_]) with ⟨home,_⟩ | allowed
  · contradiction
  exact exclusive_constructor (allowed _ (by simp [named]))

theorem pack_exclusive (checked : Obligations g f (.pack dst ids))
    (mutable_ : (g.ty dst).scopeRoot? g.records = some .mutbytes) (named : g.roots dst = some src)
    (fresh : ¬(partitioned g (.pack dst ids) ∧ (f[dst]? matches some (.partitioned ..)))) :
    SolePosition g (result g f (.pack dst ids) true) dst src.first :=
  exclusive_constructor (((checked.2 (by simp [mutable_])).resolve_left fresh) _ (by simp [named]))

end Vive.Core.Typing
