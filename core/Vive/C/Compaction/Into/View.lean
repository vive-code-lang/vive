-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Into.Reader
import Vive.C.Compaction.Worker.Actions
import Vive.C.Compaction.Layout

/-! A shared iterator view points to the first unread object. Empty
results use a null pointer, so no address arithmetic is needed. -/
namespace Vive.C.Compaction.Into
variable {w : Worker} {t : Types} {s : State α} {c : Cursor α} {lookup : Lookup} {l : Layout}

def full (c : Cursor α) : View α :=
  ⟨if c.count = 0 then none else some ⟨c.storage,c.read⟩,c.count⟩

def referenced (s : State α) := s.write tmp (.reference resident)
def reported (s : State α) (c : Cursor α) := (referenced s).write dst (.word c.count.toUInt64)
def borrowed (s : State α) (c : Cursor α) := (referenced s).write dst (.view (full c))

theorem fits64 (fit : l.Fits cap) (size : l.bits ≤ 64) (ok : n ≤ cap) : n < 2^64 := by
  have pos := Nat.mul_le_mul_left cap fit.positive
  have power : 2^l.bits ≤ 2^64 := Nat.pow_le_pow_right (by decide) size
  have := fit.size
  omega

theorem word_eq (ok : n < 2^64) : n.toUInt64.toNat = n := by
  simpa [UInt64.toNat_ofNat] using Nat.mod_eq_of_lt ok

private theorem deref (ready : s resident = some (.cursor c)) :
    (referenced s).loadCursor (.deref tmp) = some c := by
  simp [State.loadCursor,referenced,State.cursor,show resident ≠ tmp by decide,ready]

theorem Form.length (f : Form w t (.count p q)) (ready : s resident = some (.cursor c)) :
    w.Completes lookup w.entry s ⟨true,reported s c,4,[]⟩ := by
  let post := reported s c
  have done : w.Completes lookup "L3" post ⟨true,post,1,[]⟩ := .ret f.fetch
  have jump := done.jump (pc:="L2") f.fetch
  have size := jump.measure (pc:="L1") f.fetch (deref ready)
  rw [f.entry]
  exact size.borrow f.fetch

theorem reported_places (s : State α) (c : Cursor α) :
    reported s c dst = some (.word c.count.toUInt64) ∧ reported s c resident = s resident := by
  simp [reported,referenced,show resident ≠ dst by decide,show resident ≠ tmp by decide]

theorem Form.view (f : Form w t (.view p q)) (ready : s resident = some (.cursor c)) (inside : c.read ≤ c.storage.len) :
    w.Completes lookup w.entry s ⟨true,borrowed s c,4,[]⟩ := by
  have all : c.view 0 c.count = some (full c) := by simp [Cursor.view,full,Cursor.count,inside]
  have loan : (Operation.whole dst (.deref tmp) t.element).step (referenced s) "L3" "L3" =
      some (.go "L3" (borrowed s c) []) := by simp [Operation.step,deref ready,all,borrowed]
  let post := borrowed s c
  have done : w.Completes lookup "L2" post ⟨true,post,1,[]⟩ := .ret f.fetch
  have jump := done.jump (pc := "L3") f.fetch
  have slice := jump.test (pc := "L1") f.fetch loan
  rw [f.entry]
  exact slice.borrow f.fetch

theorem borrowed_places (s : State α) (c : Cursor α) :
    borrowed s c dst = some (.view (full c)) ∧ borrowed s c resident = s resident ∧
      ∀ p, p ≠ tmp → p ≠ dst → borrowed s c p = s p := by
  refine ⟨State.here _,?_,?_⟩
  · simp [borrowed,referenced,show resident ≠ tmp by decide,show resident ≠ dst by decide]
  · intro p b d; simp [borrowed,referenced,b,d]

theorem view_window (model : c.Models cap logical) (fits : l.Fits cap) :
    (full c).len = logical.unread.length ∧ ((full c).first = none ↔ logical.unread = []) ∧
    ∀ i x, logical.unread[i]? = some x → (full c).first = some ⟨c.storage,c.read⟩ ∧
      c.storage.data (c.read+i) = some x ∧ l.Access cap (c.read+i) := by
  have size : c.count = logical.unread.length := by unfold Cursor.count; have := model.len_eq; omega
  refine ⟨size,?_,?_⟩
  · simp [full,size,List.length_eq_zero_iff]
  · intro i x seen
    have inside := (List.getElem?_eq_some_iff.mp seen).1
    have nonempty : c.count ≠ 0 := by omega
    have := model.len_eq
    have := model.order
    exact ⟨by simp [full,nonempty],model.back.cell seen,fits.access (by omega)⟩

end Vive.C.Compaction.Into
