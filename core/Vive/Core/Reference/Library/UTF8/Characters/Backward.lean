-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Forward
import Vive.Core.Reference.Library.UTF8.Characters.BackwardBits

/-! A reverse scan visits at most three continuation bytes. Each
    visit preserves the scalar value of the remaining header and
    the accumulated low bits. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

open Collection (Input evaluate index Question)
open Collection.Stages
variable {r : Input} {a : Letter}
@[simp] theorem add (x y k) : evaluate r (Plan.add x y k)=Payload.add (evaluate r x) (evaluate r y) k := by
  simp [Plan.add,Payload.add]
private theorem lastHeader (h : Present r a) (eq : index r pos=a.base) (got : evaluate r byte=(stream r a 0).toUInt64)
    (bits : (Payload.reverse (stream r a) 0 (evaluate r acc) off).toNat=a.code) :
    Continues r (Plan.lastHeader pos acc byte off) (decoded r a.base a.code) := by
  apply Continues.then_ (starts _ got)
  intro v head_
  have val : index r (Plan.add acc v.1 off)=a.code := by
    rw [index,add,head_.1]; exact bits
  exact accept eq val h.valid.unicode
private theorem lastByte (h : Present r a) (got : evaluate r byte=(stream r a 0).toUInt64) :
    Question.test r (Plan.continuations byte)=false := by
  rw [continuation_ got]; exact decide_eq_false h.valid.lead
private theorem loop (h : Present r a) (fuel : Nat) (le : j≤fuel) (in_ : j<a.width)
    (eq : index r pos=a.base+j) (got : evaluate r byte=(stream r a j).toUInt64)
    (bits : (Payload.reverse (stream r a) j (evaluate r acc) off).toNat=a.code) :
    Continues r (Plan.backward pos acc byte off fuel) (decoded r a.base a.code) := by
  induction fuel generalizing j pos byte acc off with
  | zero =>
    have e : j=0 := by omega
    subst j
    exact false_ (lastByte h got) (lastHeader h eq got bits)
  | succ n ih =>
    cases j with
    | zero => exact false_ (lastByte h got) (lastHeader h eq got bits)
    | succ j =>
      have yes : Question.test r (Plan.continuations byte) := by
        rw [continuation_ got]
        exact decide_eq_true (h.valid.cont (by omega) in_)
      have next : index r (pos-1)=a.base+j := by rw [earlier eq (by omega)]; omega
      refine true_ yes ?_
      apply Continues.then_ (h.byte next (by omega))
      intro b e
      apply ih (j:=j) (by omega) (by omega) next e
      rw [add,band,got]
      exact bits

private theorem short (h : Present r a) (small : (stream r a (a.width-1)).toNat<128) :
    a.width=1 ∧ (stream r a (a.width-1)).toNat=a.code := by
  have len := h.valid.size
  have one : a.width=1 := by
    by_cases lt : 1<a.width
    · have mark : continuation (stream r a (a.width-1)).toNat := h.valid.cont (by omega) (by omega)
      unfold continuation at mark; omega
    · omega
  refine ⟨one,?_⟩
  rw [one] at small ⊢
  change (data r a.base).toNat < 128 at small
  rw [h.valid.point]
  simp [codePoint,number,head,stream,next,small]
theorem backward (h : Present r a) (end_ : index r Plan.limit=a.end_) :
    Continues r Plan.last (decoded r a.base a.code) := by
  have len := h.valid.size
  have eq : index r Plan.lastPos=a.base+(a.width-1) := by
    unfold Plan.lastPos Letter.end_ at *
    rw [earlier end_ (by omega)]; omega
  apply Continues.then_ (h.byte eq (by omega))
  intro b got
  have val : index r b=(stream r a (a.width-1)).toNat := by rw [index,got,UInt8.toNat_toUInt64]
  have test : Question.test r (.cmp .lt b 128)=decide ((stream r a (a.width-1)).toNat<128) := by
    rw [Collection.Laws.lt,val]; rfl
  by_cases yes : (stream r a (a.width-1)).toNat<128
  · obtain ⟨one,code⟩ := short h yes
    exact true_ (test.trans (decide_eq_true yes)) (accept (by omega) (val.trans code) h.valid.unicode)
  · apply false_ (test.trans (decide_eq_false yes))
    apply loop h _ (by omega) (by omega) eq got
    change (Payload.reverse (stream r a) (a.width-1) 0 0).toNat=a.code
    rw [h.valid.width,Payload.back h.valid.scalar,h.valid.point]

end Vive.Core.Reference.Library.UTF8.Characters
