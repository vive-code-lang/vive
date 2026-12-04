-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF16.Cursor
import Vive.Core.Reference.Library.UTF16.Conversion
import Vive.Core.Reference.Library.UTF8.Characters.Frame

/-! Represent a UTF-16 iterator in the selected frame by its
    unread byte bounds and held low surrogate, if present. -/
namespace Vive.Core.Reference.Library.UTF16

open Collection (Input index value interpret)
open Collection.Stages (Continues)
open UTF8.Characters.Plan (owner front limit)
namespace Cursor
variable (s : Cursor)
def env : Input := {s.chars.env with scalar := fun k => if k="pending" then s.spare.toUInt64 else s.chars.env.scalar k}
@[simp] theorem held_ : index s.env Plan.hold=s.spare := UInt64.toNat_ofNat_of_lt' (by change s.spare<2^64; have := s.small; omega)
@[simp] theorem left : index s.env front=s.chars.lo := UTF8.Characters.Frame.front_ s.chars
@[simp] theorem right : index s.env limit=s.chars.hi := UTF8.Characters.Frame.back_ s.chars
@[simp] theorem owner_ : value s.env owner=s.chars.owner := rfl
theorem input : interpret s.env Plan.args=s.slots none := rfl
theorem present (h : s.chars.item false=some a) : UTF8.Characters.Present s.env a :=
  ⟨(s.chars.chosen h).valid,Nat.le_trans (s.chars.chosen h).upper s.chars.high,s.chars.bound⟩
theorem first (h : s.chars.item false=some a) :
    Continues s.env UTF8.Characters.Plan.first (UTF8.Characters.decoded s.env a.end_ a.code) :=
  UTF8.Characters.forward (s.present h) (s.left.trans (s.chars.chosen h).hit.symm)
theorem advanced_ (a : UTF8.Characters.Letter) (h : s.chars.item false=some a) :
    (s.onward a h).chars.lo=a.end_ ∧ (s.onward a h).chars.hi=s.chars.hi := by
  change (s.chars.next false).window.lo=_ ∧ (s.chars.next false).window.hi=_
  rw [s.chars.moved h]; exact ⟨rfl,rfl⟩
theorem end_ : s.step.chars.hi=s.chars.hi := by
  by_cases e : s.spare=0
  · cases h : s.chars.item false
    · rw [(s.miss e h).2]
    · rw [(s.found e h).2]; exact (s.advanced_ _ h).2
  · rw [(s.spare_ e).2]; rfl
def packet (x : Nat) := Packet s.env s.step.chars.lo s.step.spare x
theorem arrives (e : s.spare=0) (h : s.chars.item false=some a) :
    Continues s.env Plan.first (s.packet (initial a.code)) := by
  have v := (s.chars.chosen h).valid.unicode
  unfold packet
  rw [(s.found e h).2,(s.advanced_ a h).1]
  exact (s.first h).then_ (fun _ x => converted x v (s.held_.trans e))
theorem second (e : s.spare≠0) : Continues s.env Plan.after (s.packet s.spare) := by
  unfold packet
  rw [(s.spare_ e).2]
  exact emitted front 0 Plan.hold s.left rfl s.held_ s.small
theorem output (p : Plan.Packet) (ok : s.packet x p) :
    interpret s.env (Plan.fields p.pos p.spare (term p.value))=s.step.slots (some x) := by
  have own : s.step.chars.owner=s.chars.owner := by simp [UTF8.Characters.Cursor.owner]
  have data : value s.env (term p.value)=unit x := by rw [supplied,ok.value]
  have token_ : value s.env (Plan.token p.pos p.spare)=s.step.token := by
    rw [token,s.end_]
    simp [Plan.token,UTF8.Characters.Frame.word _ ok.pos,UTF8.Characters.Frame.word _ s.right,UTF8.Characters.Frame.word _ ok.spare]
  simp [Plan.fields,slots,interpret,own,data,token_]
end Cursor

end Vive.Core.Reference.Library.UTF16
