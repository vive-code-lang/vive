-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Resize.Model

/-! Each active loop traverses a suffix of a fixed logical ring.
    Truncation opens a gap from its left edge. Growth fills an
    initially vacant suffix of the final ring from the same edge. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Resize
open Adapter

structure Run (α : Type) [Resident α] (k : Kind) where
  r : Offer α
  first : Nat
  i : Nat
  begins : first ≤ i
  live : i < r.deq.len
  fills : k = .resize → ∀ j, first ≤ j → j < r.deq.len → r.deq.get j = r.item
  saved : Slots

def Run.cut (r : Offer α) (h : classify r = .cut) (saved : Slots) : Run α .cut :=
  ⟨r,target r,target r,Nat.le_refl _,holds h,fun e => by contradiction,saved⟩
def Run.fill (r : Offer α) (h : classify r = .grow true) (saved : Slots) : Run α .resize where
  r := {r with deq := enlarged r,valid := valid (holds h).2,mem := (reserve r).mem}
  first := r.deq.len
  i := r.deq.len
  begins := Nat.le_refl _
  live := by
    have long := (holds h).1
    change r.deq.len < (enlarged r).len; rw [size]; unfold need; omega
  fills _ _ := repeated
  saved

def Run.gap {k} (x : Run α k) (i : Nat) :=
  if k = .cut then x.r.deq.gapAt x.first i else x.r.deq.gapAt i x.r.deq.len
def Run.final {k} (x : Run α k) := if k = .cut then x.r.deq.retain x.first else x.r.deq
def Run.rem {k} (x : Run α k) := x.r.deq.len-x.i
theorem Run.bounded (x : Run α k) : x.i < x.r.deq.cap := Nat.lt_of_lt_of_le x.live x.r.valid.bound
theorem Run.last (x : Run α k) (h : x.i+1=x.r.deq.len) : (x.gap (x.i+1)).storage = x.final.image.storage := by
  have a := x.begins
  rw [h]; unfold gap final
  split
  · exact x.r.valid.suffix_gap (by omega)
  · simp

def Run.after (x : Run α k) :=
  if k = .cut then Reference.release (Resident.value (x.r.deq.get x.i)) x.r.mem else x.r.mem
def Run.settled (x : Run α k) :=
  if k = .cut then settle x.r.deq x.i x.r.mem else x.r.mem

def Run.advance (x : Run α k) (h : x.i+1 < x.r.deq.len) (saved : Slots) : Run α k :=
  {x with r := {x.r with mem := x.after},i := x.i+1,begins := Nat.le_succ_of_le x.begins,live := h,saved}

theorem Run.advanced (x : Run α k) (h : x.i+1 < x.r.deq.len) (slots) :
    (x.advance h slots).settled = x.settled := by
  cases k
  · exact (settle_next x.live).symm
  · rfl

theorem Run.finished (x : Run α k) (h : x.i+1 = x.r.deq.len) : x.settled = x.after := by
  cases k
  · change settle x.r.deq x.i x.r.mem = _
    rw [settle_next x.live,Resize.settled (Nat.le_of_eq h.symm)]; rfl
  · rfl

inductive Step where | done | more (wrap : Bool)
  deriving DecidableEq
def edge (x : Run α k) := x.r.deq.pos x.i+1 = x.r.deq.cap
instance (x : Run α k) : Decidable (edge x) := inferInstanceAs (Decidable (_ = _))
def turn (x : Run α k) := if x.i+1=x.r.deq.len then Step.done else .more (decide (edge x))
theorem stops (x : Run α k) (h : turn x = .done) : x.i+1=x.r.deq.len := by
  unfold turn at h; split at h <;> first | assumption | contradiction
theorem progresses (x : Run α k) (h : turn x = .more b) : x.i+1 < x.r.deq.len ∧ decide (edge x) = b := by
  have live := x.live
  unfold turn at h; split at h
  · contradiction
  · exact ⟨by omega,Step.more.inj h⟩

inductive Phase where | start (t : Path) | loop (step : Step)
  deriving DecidableEq
def Phase.all : List Phase :=
  [.start .same,.start .cut,.start (.grow false),.start (.grow true),.loop .done,.loop (.more false),.loop (.more true)]
theorem Phase.covers (t : Phase) : t ∈ Phase.all := by
  rcases t with (_ | _ | (_ | _)) | (_ | (_ | _)) <;> decide

def Input (α : Type) [Resident α] (k : Kind) : Phase → Type
  | .start t => Sample (classify (α:=α)) t
  | .loop t => Sample (turn (α:=α) (k := k)) t
def initial (k : Kind) (r : Offer α) : Input α k (.start (classify r)) := ⟨r,rfl⟩
def node (x : Run α k) : Input α k (.loop (turn x)) := ⟨x,rfl⟩
def request (k : Kind) : (s : Phase) → Input α k s → Offer α
  | .start _,x => x.val | .loop _,x => x.val.r
def saved (k : Kind) : (s : Phase) → Input α k s → Slots
  | .start _,_ => #[] | .loop _,x => x.val.saved
def units (k : Kind) : (s : Phase) → Input α k s → Nat
  | .start .cut,x => if k = .resize then excess x.val else 0
  | _,_ => 0
def potential (k : Kind) : (s : Phase) → Input α k s → Nat
  | .start _,x => k.work x.val+1 | .loop _,x => x.val.rem
def goal (k : Kind) : (s : Phase) → Input α k s → Flow.End Slots Memory
  | .start _,x => let o := k.result x.val; ⟨o.ok,k.args x.val o.deq,o.mem⟩
  | .loop _,x => ⟨true,k.args x.val.r x.val.final,x.val.settled⟩

end Resize

end Vive.Core.Reference.Library.WordDeque
