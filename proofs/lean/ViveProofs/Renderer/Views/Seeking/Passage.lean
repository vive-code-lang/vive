-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Seeking.Rows
import Vive.C.Views.Worker.Passage

/-! The scalar path of an accepted byte returns to the
    physical search header including its next prelude. -/
namespace ViveProofs.Renderer.Views.Seeking
open Vive C.Views C.Views.Seeking
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len key : UInt64} {a : Descriptor} {heap : Heap}
open C.Views.Program (Passage ClosedAt advance)
variable {get : C.Views.Program.Resolver}
variable {k : Shape w p} {x : UInt8}

private theorem closed (action : C.Views.Seeking.Action p state b next lbl) (hit : w.fetch l = some b) : ClosedAt get w l := by
  intro call_ eq
  rw [hit] at eq
  cases action <;> cases eq

private theorem advanced (action : C.Views.Seeking.Action p state b next lbl) (hit : w.fetch l = some b)
    (eval : b.eval w.vars data heap = some (.running f)) :
    advance get w ⟨l,data,heap⟩ ks = .go w f ks := by
  cases action <;> simp [advance,hit,C.Views.Program.ordinary,C.Views.step,eval]

theorem path (h : At k s a i end_ key) (span : i < end_) (fit : i < a.len) (read : a.load? heap i = some x)
    (ok : p.query.permit key x = some true) (chain : C.Views.Seeking.Path w p loc status n) :
    Passage get Packed.portable n (.go w ⟨loc,frame k s i x status,heap⟩ ks)
      (.go w ⟨p.head,written k s x (i+1),heap⟩ ks) := by
  induction chain with
  | done => exact .done
  | more hit op _ ih =>
    apply Passage.step (closed op hit)
    rw [advanced op hit (move h span fit read ok op)]
    exact ih

private theorem leading (rows : C.Views.Seeking.Path w p l .enter n) :
    advance get w ⟨l,s,heap⟩ ks = Program.ordinary get w ⟨l,s,heap⟩ ks := by
  cases rows with
  | more hit op _ => rw [advance,hit]; cases op <;> rfl

theorem opens (k : Shape w p) : advance get w ⟨p.direct,s,heap⟩ ks =
    Program.ordinary get w ⟨p.direct,s,heap⟩ ks := leading k.steps

end ViveProofs.Renderer.Views.Seeking
