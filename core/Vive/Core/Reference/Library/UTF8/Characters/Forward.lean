-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Fields

/-! A forward scan reads the header and exactly the indicated
    continuations. It returns the scalar and its next boundary. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

open Collection (Input evaluate index)
open Collection.Stages
variable {r : Input} {a : Letter}
structure Present (r : Input) (a : Letter) : Prop where
  valid : a.valid (data r)
  within : a.end_≤total r
  bound : total r<2^64
abbrev stream (r : Input) (a : Letter) := next (data r) a.base
theorem Present.at_ (h : Present r a) (lt : j<a.width) : a.base+j<total r := by
  have v := h.within; unfold Letter.end_ at v; omega
theorem Present.byte (h : Present r a) (eq : index r pos=a.base+j) (lt : j<a.width) :
    Continues r (Plan.read pos) (fun w => evaluate r w=(stream r a j).toUInt64) :=
  supplied_byte eq (h.at_ lt)
theorem Present.value (h : Present r a) :
    (Payload.forward (stream r a) (a.width-1)).toNat = a.code := by
  rw [h.valid.width,Payload.decoded h.valid.scalar,h.valid.point]
private theorem append (b : UInt8) (h : evaluate r y=b.toUInt64) :
    evaluate r (Plan.append x y)=Payload.append (evaluate r x) b := by
  simp only [Plan.append,combine,shift,band,h]; rfl

private theorem loop (h : Present r a) (n : Nat) (eq : j+1+n=a.width)
    (read : index r pos=a.base+(j+1)) (val : evaluate r x=Payload.forward (stream r a) j) :
    Continues r (Plan.forward n pos x) (decoded r a.end_ a.code) := by
  induction n generalizing j pos x with
  | zero =>
    have end_ : index r pos=a.end_ := by unfold Letter.end_; omega
    have value : index r x=a.code := by rw [index,val,show j=a.width-1 by omega,h.value]
    exact accept end_ value h.valid.unicode
  | succ n ih =>
    have le : j+1<a.width := by omega
    apply Continues.then_ (h.byte read le)
    intro v b
    apply ih (j:=j+1) (by omega)
    · rw [offset read (h.at_ le) h.bound]; omega
    · rw [append _ b,val,Payload.joined]
theorem forward (h : Present r a) (pos : index r Plan.front=a.base) :
    Continues r Plan.first (decoded r a.end_ a.code) := by
  have width := h.valid.size
  have eq : index r Plan.front=a.base+0 := pos
  apply Continues.then_ (h.byte eq width.1)
  intro byte b
  apply Continues.then_ (starts _ b)
  intro v packet
  have number : v.2=a.width-1 := by rw [packet.2,h.valid.width]; rfl
  apply loop h _ (j:=0) (by omega)
  · exact offset eq (h.at_ width.1) h.bound
  · exact packet.1

end Vive.Core.Reference.Library.UTF8.Characters
