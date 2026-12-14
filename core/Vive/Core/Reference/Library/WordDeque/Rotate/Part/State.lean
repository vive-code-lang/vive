-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Pieces
import Vive.Core.Reference.Library.WordDeque.Arithmetic

/-! The two directional counts stay fixed. The current head and the
    remaining distance change together after each interval move. -/
namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part
variable {α : Type} [Resident α]

structure Run (α : Type) [Resident α] extends Request α where
  initial : UInt64
  rest : Nat
  fits : rest ≤ deq.len
  spare : deq.len < deq.cap
  saved : Slots := #[]

namespace Run
variable (s : Run α)
def dir := if s.a.toNat ≤ s.b.toNat then Operation.left else .right
def chunk := width s.dir s.deq s.rest
def moved := turn s.dir s.deq s.chunk
def result := turn s.dir s.deq s.rest
def start (r : Request α) (fit : min r.a.toNat r.b.toNat ≤ r.deq.len) (spare : r.deq.len < r.deq.cap) : Run α :=
  ⟨r,r.deq.head.toUInt64,_,fit,spare,#[]⟩
def next (slots : Slots) : Run α := {s with
  deq := s.moved
  valid := valid s.dir s.valid (Nat.le_trans (width_le ..).1 s.fits)
  rest := s.rest-s.chunk
  fits := by rw [moved,length];exact Nat.le_trans (Nat.sub_le ..) s.fits
  spare := by simp only [moved,length,cap];exact s.spare
  saved := slots }

theorem remains (slots) : (s.next slots).result = s.result := by
  change turn s.dir (turn s.dir s.deq s.chunk) (s.rest-s.chunk) = _
  have total : s.chunk+(s.rest-s.chunk)=s.rest := Nat.add_sub_of_le (width_le ..).1
  have fit : s.chunk+(s.rest-s.chunk) ≤ s.deq.len := by rw [total]; exact s.fits
  rw [compose _ s.valid fit,total];rfl
end Run

inductive Phase where | start | stop | move (dir : Operation)
  deriving DecidableEq
def Phase.all := [Phase.start,.stop,.move .left,.move .right]
theorem Phase.covers (t : Phase) : t ∈ Phase.all := by rcases t with _|_|(_|_) <;> decide
def Phase.holds (s : Run α) : Phase → Prop
  | .start => s.initial=s.deq.head.toUInt64 ∧ s.rest=min s.a.toNat s.b.toNat
  | .stop => s.rest=0
  | .move q => 0<s.rest ∧ s.dir=q
abbrev Input (α : Type) [Resident α] (t : Phase) := {s : Run α // t.holds s}
def phase (s : Run α) := if s.rest=0 then Phase.stop else .move s.dir
def node (s : Run α) : Input α (phase s) := ⟨s,by
  unfold phase; split
  · assumption
  · exact ⟨by omega,rfl⟩⟩

theorem live (x : Input α (.move q)) : Straight q x.val.deq x.val.chunk := by
  have h := straight x.val.dir x.val.valid x.property.1 x.val.fits x.val.spare
  change Straight x.val.dir _ x.val.chunk at h
  rw [x.property.2] at h; exact h

def budget (t : Phase) (x : Input α t) :=
  (if t=.start then 2 else 1)+pieces x.val.dir x.val.deq x.val.rest

end Vive.Core.Reference.Library.WordDeque.Rotate.Part
