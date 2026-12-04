-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Payload
import Vive.Core.Reference.Library.UTF8.Characters.Plan
import Vive.Core.Reference.Library.UTF8.Views.Model

/-! The symbolic decoder obtains the header width and payload
    from the source octet and checks the final scalar domain. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

open Collection (Input evaluate index Question)
open Collection.Stages
open Plan (Word)
variable {r : Input}
abbrev data := Views.bytes .string
abbrev total := Views.total .string
theorem supplied_byte (h : index r i=j) (le : j<total r) :
    Continues r (Plan.read i) (fun w => evaluate r w=(data r j).toUInt64) := by
  apply checked
  · rw [Views.present,h]; exact decide_eq_true le
  · rw [Views.fetched,h]
@[simp] theorem band (w k) : evaluate r (Plan.band w k)=evaluate r w &&& k := rfl
@[simp] theorem shift (w k) : evaluate r (Plan.shift w k)=evaluate r w <<< k.toUInt64 := (UInt64.shiftLeft_eq_shiftLeft_mod ..).symm
@[simp] theorem combine (v w) : evaluate r (Plan.combine v w)=evaluate r v ||| evaluate r w := rfl
@[simp] theorem continuation_ {b : UInt8} (h : evaluate r w=b.toUInt64) :
    Question.test r (Plan.continuations w)=decide (continuation b.toNat) := by
  change ((evaluate r w &&& 192) == 128)=_
  apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,decide_eq_true_eq,h,Window.mark]
theorem offset (h : index r i=j) (inside : j<upper) (bound : upper<2^64) :
    index r (i+1)=j+1 := by rw [Collection.Laws.add _ (by rw [h,Collection.Laws.atOne]; omega),h,Collection.Laws.atOne]
theorem earlier (h : index r i=j) (inside : 0<j) : index r (i-1)=j-1 := by
  rw [Collection.Laws.sub _ (by rw [h,Collection.Laws.atOne]; omega),h,Collection.Laws.atOne]
@[simp] theorem lit (n : Nat) (h : n<2^64) : index r (OfNat.ofNat n : Word)=n := UInt64.toNat_ofNat_of_lt' h
theorem starts (b : UInt8) (h : evaluate r w=b.toUInt64) :
    Continues r (Plan.header w) (fun d => evaluate r d.1=Payload.first b ∧ d.2=width b.toNat-1) := by
  have val : index r w=b.toNat := by rw [index,h,UInt8.toNat_toUInt64]
  unfold Continues Plan.header
  simp only [Adapter.Diagram.eval,Collection.Laws.lt,val,decide_eq_true_eq]
  change ∃ v, (if b.toNat<128 then _ else if b.toNat<224 then _ else if b.toNat<240 then _ else _) = some v ∧ _
  unfold Payload.first width
  split
  · exact ⟨_,rfl,h,rfl⟩
  split
  · exact ⟨_,rfl,by rw [band,h]; rfl,rfl⟩
  split <;> exact ⟨_,rfl,by rw [band,h]; rfl,rfl⟩

instance (n) : Decidable (unicode n) := inferInstanceAs (Decidable (_ ∧ _))
theorem legal (r : Input) (v : Word) (y z : Collection.Tree α) :
    (Plan.valid_ v y z).eval (Question.test r)=
    (if unicode (index r v) then y else z).eval (Question.test r) := by
  simp only [Plan.valid_,Adapter.Diagram.eval,Collection.Laws.le,Collection.Laws.lt,decide_eq_true_eq]
  let i := index r v
  change (if i≤1114111 then if 55296≤i then if 57343<i then _ else _ else _ else _) =
    (if unicode i then y else z).eval _
  by_cases h : unicode i
  · rw [if_pos h,if_pos h.1]
    rcases h.2 with low | hi
    · rw [if_neg (by omega)]
    · rw [if_pos (by omega),if_pos (by omega)]
  · rw [if_neg h]
    by_cases b : i≤1114111
    · have e : 55296≤i ∧ i≤57343 := by unfold unicode at h; omega
      rw [if_pos b,if_pos e.1,if_neg (by omega)]
    · rw [if_neg b]
def decoded (r : Input) (position code : Nat) (d : Word × Word) :=
  index r d.1=position ∧ index r d.2=code
theorem accept (a : index r pos=loc) (b : index r value=c) (h : unicode c) :
    Continues r (Plan.accept pos value) (decoded r loc c) := by
  refine ⟨(pos,value),?_,a,b⟩
  rw [Plan.accept,legal,b,if_pos h]; rfl

end Vive.Core.Reference.Library.UTF8.Characters
