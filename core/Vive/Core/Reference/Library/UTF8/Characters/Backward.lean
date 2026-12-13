-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Forward
import Vive.Core.Reference.Library.UTF8.Characters.BackwardBits

/-! A validated scalar ends in ASCII or a continuation. On the way
    back, the second and third octets distinguish the three possible
    multibyte widths. A two-byte lead contributes its low six bits. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

open Collection (Input evaluate index Question)
open Collection.Stages
variable {r : Input} {a : Letter}
@[simp] theorem add (x y k) : evaluate r (Plan.add x y k)=Payload.add (evaluate r x) (evaluate r y) k := by
  simp [Plan.add,Payload.add]
private theorem shape (h : Present r a) (lt : j<a.width) (got : evaluate r x=(stream r a j).toUInt64) :
    (index r x<128 ↔ a.width=1) ∧ (index r x<192 ↔ j≠0 ∨ a.width=1) := by
  rw [index,got,UInt8.toNat_toUInt64]
  by_cases z : j=0
  · subst j
    have hd : lead (stream r a 0).toNat := h.valid.scalar.begins
    have w : a.width=width (stream r a 0).toNat := h.valid.width
    unfold lead at hd
    unfold width at w
    split at w <;> first | omega | split at w <;> first | omega | split at w <;> omega
  · have e : continuation (stream r a j).toNat := h.valid.cont (by omega) lt
    unfold continuation at e; omega

private theorem payload (h : Present r a) :
    let b := stream r a 0
    Payload.first b = if a.width=1 then b.toUInt64 else
      b.toUInt64 &&& (if a.width=2 then 63 else if a.width=3 then 15 else 7) := by
  let b := stream r a 0
  have hd : lead b.toNat := h.valid.scalar.begins
  have w : a.width=width b.toNat := h.valid.width
  change Payload.first b=_
  rw [w]; unfold width Payload.first
  split
  · rfl
  split
  · change Payload.digit b 5=Payload.digit b 6
    apply UInt64.toNat_inj.mp
    rw [Payload.mod_ _ (by decide),Payload.mod_ _ (by decide)]
    unfold lead at hd; omega
  split <;> rfl

theorem backward (h : Present r a) (end_ : index r Plan.limit=a.end_) :
    Continues r Plan.last (decoded r a.base a.code) := by
  have len := h.valid.size
  have bits : (Payload.reverse (stream r a) (a.width-1) 0 0).toNat=a.code := by
    rw [h.valid.width,Payload.back h.valid.scalar,h.valid.point]
  have p : index r Plan.lastPos=a.base+(a.width-1) := by
    unfold Plan.lastPos Letter.end_ at *
    rw [earlier end_ (by omega)]; omega
  apply Continues.then_ (h.byte p (by omega))
  intro x ex
  have bx := (shape h (by omega) ex).1
  have t : Question.test r (.cmp .lt x 128)=decide (a.width=1) := by
    rw [Collection.Laws.lt]; change decide (index r x<128)=_; simp only [bx]
  by_cases one : a.width=1
  · refine true_ (t.trans (decide_eq_true one)) (accept (by omega) ?_ h.valid.unicode)
    simp only [index,ex]
    simpa [one,Payload.reverse,Payload.add,payload h] using bits
  refine false_ (t.trans (decide_eq_false one)) ?_
  have p' : index r (Plan.lastPos-1)=a.base+(a.width-2) := by rw [earlier p (by omega)]; omega
  apply Continues.then_ (h.byte p' (by omega))
  intro y ey
  have by_ := (shape h (by omega) ey).2
  have u : Question.test r (.cmp .lt y 192)=decide (a.width≠2) := by
    rw [Collection.Laws.lt]; change decide (index r y<192)=_
    simp only [show (index r y<192) ↔ a.width≠2 by omega]
  by_cases two : a.width=2
  · refine false_ (u.trans (decide_eq_false (fun miss => miss two))) (accept (by omega) ?_ h.valid.unicode)
    simp only [index,add,band,ex,ey]
    simpa [two,Payload.reverse,Payload.add,Payload.tail,Payload.digit,payload h] using bits
  refine true_ (u.trans (decide_eq_true two)) ?_
  have p'' : index r (Plan.lastPos-1-1)=a.base+(a.width-3) := by rw [earlier p' (by omega)]; omega
  apply Continues.then_ (h.byte p'' (by omega))
  intro z ez
  have bz := (shape h (by omega) ez).2
  have v : Question.test r (.cmp .le 192 z)=decide (a.width=3) := by
    rw [Collection.Laws.le]; change decide (192≤index r z)=_
    simp only [show (192≤index r z) ↔ a.width=3 by omega]
  by_cases three : a.width=3
  · refine true_ (v.trans (decide_eq_true three)) (accept (by omega) ?_ h.valid.unicode)
    simp only [index,add,band,ex,ey,ez]
    simpa [three,Payload.reverse,Payload.add,Payload.tail,Payload.digit,payload h] using bits
  refine false_ (v.trans (decide_eq_false three)) ?_
  have four : a.width=4 := by omega
  have p''' : index r (Plan.lastPos-1-1-1)=a.base+0 := by rw [earlier p'' (by omega)]; omega
  apply Continues.then_ (h.byte p''' (by omega))
  intro b eb
  refine accept p''' ?_ h.valid.unicode
  simp only [index,add,band,ex,ey,ez,eb]
  simpa [four,Payload.reverse,Payload.add,Payload.tail,Payload.digit,payload h] using bits

end Vive.Core.Reference.Library.UTF8.Characters
