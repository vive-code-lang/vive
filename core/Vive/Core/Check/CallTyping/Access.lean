import Vive.Core.Check.CallAccess

/-! Compatible call views preserve descriptor units and cannot
    strengthen the access granted by the caller. -/
namespace Vive.Core

theorem Ty.acceptsCallArg_iff (formal actual : Ty) :
    formal.acceptsCallArg actual = true ↔ actual = formal ∨ actual.lendsView formal := by
  simp [Ty.acceptsCallArg]

theorem Ty.window_view (h : Ty.isWindow t) : t.isView := by cases t <;> first | rfl | contradiction
theorem Ty.window_loan (h : Ty.isWindow t) : t.isLoan := by cases t <;> first | rfl | contradiction
theorem Ty.window_borrowed (h : Ty.isWindow t) : t.isBorrowed := by cases t <;> first | rfl | contradiction

private theorem Ty.octet_window (h : Ty.isOctetView t) : t.isWindow := by
  unfold isOctetView at h
  split at h <;> first | contradiction | rfl

theorem Ty.lends_windows (h : Ty.lendsView actual formal) : actual.isWindow ∧ formal.isWindow := by
  have same := (Bool.and_eq_true_iff.mp h).1
  unfold sameViewLayout at same
  split at same <;> try exact ⟨rfl,rfl⟩
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp same
  exact ⟨octet_window x,octet_window y⟩

theorem Ty.window_actual (parent : Ty.isWindow dst) (ok : Ty.acceptsCallArg dst t) : t.isWindow := by
  rcases (Ty.acceptsCallArg_iff _ _).mp ok with rfl | lent
  · exact parent
  exact (Ty.lends_windows lent).1

theorem Ty.window_writer (ok : Ty.acceptsCallArg dst t) (write : dst.isExclusiveView) : t.isExclusiveView := by
  rcases (Ty.acceptsCallArg_iff _ _).mp ok with rfl | lent
  · exact write
  simpa [write] using (Bool.and_eq_true_iff.mp lent).2

theorem Ty.byteWindow_parent (ok : Ty.acceptsByteWindow dst t) : t.isByteView :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem Proc.regionLender_window {d : Proc} (h : d.regionLender records view owner) : view.ty.isWindow :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1

end Vive.Core
