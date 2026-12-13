-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Reader
import Vive.Core.Reference.Library.WordDeque.Metrics

/-! After extracting an indexed resident, move its vacancy to the
    nearer end. Choosing the front advances the head by one. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Remove
open Adapter

def index (r : Request α) := r.a.toNat
def bucket (r : Request α) := r.deq.pos (index r)
def active (r : Request α) := index r < r.deq.len
instance (r : Request α) : Decidable (active r) := inferInstanceAs (Decidable (_ < _))
def remaining (r : Request α) := r.deq.len-index r-1
def side (r : Request α) := if remaining r < index r then Side.back else .front
def units (r : Request α) := if side r = .back then remaining r else index r
theorem count (r : Request α) : units r = min (index r) (remaining r) := by unfold units side; split <;> simp_all <;> omega

def observed (r : Request α) := r.deq.items[index r]?
def selected (r : Request α) := r.deq.get (index r)
def cut (r : Request α) := r.deq.erase (index r)
def hole (r : Request α) := (cut r).hole (index r)
def shifted (r : Request α) := (cut r).contract (side r)
def result (r : Request α) := if active r then shifted r else r.deq
def spec (r : Request α) : Call :=
  ⟨r.args false .one,r.mem,r.policy,units r,true,r.extracted .one (result r).owner (observed r),r.mem⟩
abbrev Certificate (p : Checked) (proc : CheckedProc) := ScalarCall false .one (spec (α:=UInt64)) p proc
variable {r : Request α}

theorem capacity (ok : active r) : 0 < r.deq.cap := by have := r.valid.bound; unfold active at ok; omega
theorem spare (ok : active r) : (cut r).len < (cut r).cap := by
  have := r.valid.bound; unfold active at ok
  rw [cut,Ring.erase_len ok,Ring.erase_cap]; omega
theorem inside (ok : active r) : index r ≤ (cut r).len := by
  rw [cut,Ring.erase_len ok]; unfold active at ok; omega
theorem valid (r : Request α) : (result r).Valid ∧ (result r).cap = r.deq.cap := by
  unfold result; split
  · rename_i ok
    exact ⟨(r.valid.erase ok).contract (capacity ok) _,by simp [shifted,cut]⟩
  · exact ⟨r.valid,rfl⟩
theorem removed (ok : active r) : (result r).items = r.deq.items.eraseIdx (index r) ∧ (result r).len = r.deq.len-1 := by
  simp only [result,ok,↓reduceIte,shifted,Ring.contract_len,Ring.contract_items,cut,Ring.erase_len ok]; exact ⟨rfl,True.intro⟩

def stop (r : Request α) := (cut r).holeIndex (side r)
def end_ (r : Request α) := (cut r).pos (stop r)
def stride (r : Request α) := if side r = .back then 1 else r.deq.cap-1
def trip (ok : active r) : Hole.Trip α where
  r := {r with deq := cut r,valid := r.valid.erase ok}
  spare := spare ok
  first := index r
  stop := stop r
  src := inside ok
  dst := Ring.hole_le ..
  forward := decide (side r = .back)
  ordered := by
    unfold stop
    cases side r
    · exact Nat.zero_le _
    · exact inside ok

theorem travel (ok : active r) : (trip ok).count = units r := by
  change (if decide (side r = .back) then stop r-index r else index r-stop r) = _
  unfold stop units
  cases side r
  · rfl
  · change (cut r).len-index r = remaining r
    unfold cut remaining; rw [Ring.erase_len ok]; omega

def before (r : Request α) :=
  #[some (hole r).storage,word (bucket r).toUInt64,word (stride r).toUInt64,word (units r).toUInt64,word r.deq.cap.toUInt64]
def after (r : Request α) :=
  #[some (shifted r).image.storage,word (end_ r).toUInt64,word (stride r).toUInt64,word 0,word r.deq.cap.toUInt64]

private theorem steps (ok : active r) : (trip ok).stride = stride r := by
  change (if decide (side r = .back) then 1 else r.deq.cap-1) = _
  simp [stride]

theorem entering (ok : active r) : (trip ok).args = before r := by
  simp only [Hole.Trip.args,Hole.Trip.frame,steps,travel]; rfl
theorem leaving (ok : active r) : (trip ok).output = after r := by
  simp only [Hole.Trip.output,Hole.Trip.frame,steps]
  change #[some ((cut r).hole ((cut r).holeIndex (side r))).storage,word (end_ r).toUInt64,word (stride r).toUInt64,
    word 0,word r.deq.cap.toUInt64] = _
  have h : (cut r).Valid := r.valid.erase ok
  rw [h.close (spare ok)]; rfl

end Remove

end Vive.Core.Reference.Library.WordDeque
