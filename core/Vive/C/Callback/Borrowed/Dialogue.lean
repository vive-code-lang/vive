-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Borrowed.Handler
import Vive.C.Callback.Dialogue

/-! Relate the source and C interpretations of every finite adaptive dialogue of borrowed callback arguments. The host assumptions cover only the actual lengths issued along the selected path. The emitted worker proves its own status and reply for every callback. -/
namespace Vive.C.Callback.Borrowed

open Core.Reference.Library
open BorrowedCallback (Kind Packet visible returns)

def lower : BorrowedCallback.Script k → Script (Data Pointer)
  | .done r => .done r.isSome r
  | .ask packet old next => .call (inputs k packet) old fun ok slot_ => lower (next ok slot_)

def Scoped (bias : UInt64) : BorrowedCallback.Script k → Prop
  | .done _ => True
  | .ask packet old next =>
    let ans := returns bias k packet
    Bounded k packet ∧ Scoped bias (next ans.isSome (visible old ans))

def report (old ans : Slot) := Report.mk (.ofBool ans.isSome) (visible old ans)
def event (bias : UInt64) (x : BorrowedCallback.Turn k) : Event Pointer UInt64 :=
  ⟨inputs k x.data,bias,response x.reply,bias⟩
def observe (bias : UInt64) (old : Slot) (j : BorrowedCallback.Journal k) : Journal Pointer UInt64 :=
  ⟨j.turns.map (event bias),bias,report old j.result⟩

theorem updated (answer : Slot) : update (response answer) old = some (answer.isSome,visible old answer) := by
  cases answer <;> rfl

@[simp] theorem ordinary : (response ans).status ≠ .fault := by cases ans <;> intro h <;> cases h

variable {l : Port k u sym s t} (h : Handler l) (room : Enough u n)
include h room

theorem Handler.allowed (d : BorrowedCallback.Script k) (valid : Scoped bias d) :
    Allowed t.inputs l.image.signature.exceptional (machine u n t.worker) (lower d) bias := by
  induction d with
  | done _ => trivial
  | ask packet previous more ih =>
    obtain ⟨fit,next⟩ := valid
    refine ⟨l.operands _,?_⟩
    intro r state ev
    rw [h.returned room _ fit] at ev
    cases ev
    refine ⟨fun no => (ordinary no).elim,?_⟩
    intro tag v rep
    rw [updated] at rep
    cases rep
    exact ih _ _ next

theorem Handler.dialogue (d : BorrowedCallback.Script k) (old : Slot) (valid : Scoped bias d) :
    Callback.dialogue (machine u n t.worker) old (lower d) bias = some (observe bias old (d.journal bias)) := by
  induction d with
  | done r => cases r <;> rfl
  | ask packet previous more ih =>
    obtain ⟨fit,next⟩ := valid
    have got := ih _ _ next
    simp [lower,Callback.dialogue,h.returned room _ fit,ordinary,updated,got,observe,event,Journal.add,
      BorrowedCallback.Script.journal,BorrowedCallback.Journal.add]

theorem Handler.invoke (d : BorrowedCallback.Script k) (host : Host Pointer)
    (valid : Scoped bias d) (sent : host sym [] = some (lower d).encode) :
    Callback.invoke u s.worker host (machine u n) bias [] old = some (observe bias old (d.journal bias)) := by
  have empty_ : Callback.Fits s.inputs ([] : List (Data Pointer)) := by simp [Callback.Fits,l.linked.owner]
  rw [l.image.invoke (lower d) (machine u n) host empty_ sent (h.allowed room d valid)]
  exact h.dialogue room d old valid

end Vive.C.Callback.Borrowed
