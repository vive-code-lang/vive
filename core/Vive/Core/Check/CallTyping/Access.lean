import Vive.Core.Check.CallAccess

/-! A shared reborrow retains the carrier and layout of its exclusive view.
    A byte projection needs a byte parent, and a region lender needs a window. -/
namespace Vive.Core

theorem Ty.sharedView_cases (h : Ty.sharedView? actual = some formal) :
    (∃ fmt, actual = Ty.bytesOf true fmt ∧ formal = Ty.bytesOf false fmt) ∨
    ∃ t, actual = .view true t ∧ formal = .view false t := by
  unfold Ty.sharedView? at h
  split at h
  · exact .inl ⟨none, rfl, (Option.some.inj h).symm⟩
  · exact .inl ⟨some _, rfl, (Option.some.inj h).symm⟩
  · exact .inr ⟨_, rfl, (Option.some.inj h).symm⟩
  · cases h

theorem Ty.acceptsCallArg_iff (formal actual : Ty) :
    formal.acceptsCallArg actual = true ↔ actual = formal ∨ actual.sharedView? = some formal := by
  unfold Ty.acceptsCallArg Ty.reborrowsAs
  cases actual.sharedView? <;> simp

theorem Ty.byteView_actual (parent : Ty.isByteView dst) (ok : Ty.acceptsCallArg dst t) : t.isByteView := by
  rcases (Ty.acceptsCallArg_iff _ _).mp ok with rfl | shared
  · exact parent
  rcases Ty.sharedView_cases shared with ⟨fmt,rfl,_⟩ | ⟨_,_,rfl⟩
  · cases fmt <;> rfl
  · contradiction

theorem Ty.window_actual (parent : Ty.isWindow dst) (ok : Ty.acceptsCallArg dst t) : t.isWindow := by
  rcases (Ty.acceptsCallArg_iff _ _).mp ok with rfl | shared
  · exact parent
  rcases Ty.sharedView_cases shared with ⟨fmt,rfl,_⟩ | ⟨_,rfl,_⟩
  · cases fmt <;> rfl
  · rfl

theorem Ty.byteWindow_parent (ok : Ty.acceptsByteWindow dst t) : t.isByteView :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem Proc.regionLender_window {d : Proc} (h : d.regionLender records view owner) : view.ty.isWindow :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1

end Vive.Core
