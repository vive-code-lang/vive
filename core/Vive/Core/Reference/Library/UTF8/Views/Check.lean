-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Views.Model

/-! The computed bit at an offset identifies exactly a character
    boundary of the window. A successful octet read gives the
    byte at that relative position. -/
namespace Vive.Core.Reference.Library.UTF8

namespace Views

open Collection
open Plan (left right pos)
open Adapter (Diagram)
variable {f : Form} {r : Input} {i : Collection.Scalar}
abbrev eval (r : Input) (t : Plan.Reply) := t.eval (Question.test r)
local notation "n" => (index r i)
theorem atLength (h : bounded f r) : index r (Plan.length_ f)=total f r := Laws.atLength _ _ h
private theorem lead_eval (lt : n<total f r) (y z) :
    eval r (Plan.lead f i y z) = eval r (if edge f r n then y else z) := by
  unfold Plan.lead Plan.load
  simp only [eval,Diagram.eval,present,decide_eq_true lt,↓reduceIte,mask]
  by_cases h : continuation (bytes f r n).toNat <;> simp [edge,Boundary,lt,Nat.ne_of_lt lt,h]
theorem source_eval (o : f≠.borrowed) (bound : bounded f r) (y z) :
    eval r (Plan.boundary f i y z) = eval r (if edge f r n then y else z) := by
  unfold Plan.boundary
  simp only [o,↓reduceIte,eval,Diagram.eval,Laws.le,Laws.eq,atLength bound,decide_eq_true_eq]
  by_cases h : total f r≤n
  · by_cases e : n=total f r <;> simp [h,e,edge,Boundary,Nat.not_lt.mpr h]
  · rw [if_neg h]; exact lead_eval (Nat.lt_of_not_ge h) y z
theorem point (h : Fits f r) (le : n≤count r) (y z) :
    eval r (Plan.boundary f (Plan.absolute i) y z) = eval r (if accepted f r n then y else z) := by
  let j := Plan.absolute i
  have abs_ := h.absolute le
  have inside : index r j ≤ index r right := by rw [abs_]; have := h.order; unfold count at le; omega
  simp only [accepted,le,true_and,←abs_]
  change eval r (Plan.boundary f j y z)=eval r (if edge f r (index r j) then y else z)
  by_cases o : f=.borrowed
  · unfold Plan.boundary
    rw [if_pos o]
    by_cases lo : index r j=index r left
    · simp [eval,Diagram.eval,lo,h.first]
    by_cases hi : index r j=index r right
    · simp [eval,Diagram.eval,hi,h.last]
    have lt : index r j<total f r := by have := h.end_; omega
    simp only [eval,Diagram.eval,Laws.eq,lo,hi,decide_false,Bool.false_eq_true,↓reduceIte]
    exact lead_eval lt y z
  · exact source_eval o h.bound y z
@[simp] theorem Fits.low (h : Fits f r) : accepted f r 0 := ⟨Nat.zero_le _,h.first⟩
@[simp] theorem Fits.high (h : Fits f r) : accepted f r (count r) := ⟨Nat.le_refl _,by
  rw [count,Nat.add_sub_of_le h.order]; exact h.last⟩
private def checkTest (f : Form) (i : Collection.Scalar) (y z : Plan.Reply) : Plan.Reply :=
  let test := Plan.boundary f (Plan.absolute i) y z
  if f=.borrowed then .branch (.cmp .le i Plan.width) test z
  else .branch (.cmp .le Plan.width i) (.branch (.cmp .eq i Plan.width) y z) test
private theorem test_eval (h : Fits f r) (y z) :
    eval r (checkTest f i y z)=eval r (if accepted f r n then y else z) := by
  unfold checkTest
  by_cases le : n≤count r
  · have hit := point h le y z
    unfold eval at hit
    by_cases eq : n=count r
    · split <;> simp [eval,Diagram.eval,h.size,eq,hit,h.high]
    · have no : ¬count r≤n := by omega
      split <;> simp [eval,Diagram.eval,h.size,le,no,hit]
  · have gt : count r≤n := by omega
    have ne : n≠count r := by omega
    split <;> simp [eval,Diagram.eval,h.size,accepted,le,gt,ne]
def expected (r : Input) (fields : List Term) (p : Prop) [Decidable p] :=
  Laws.observed r fields 1 (some [Value.word (if p then 1 else 0)])
theorem check (h : Fits f r) : (Plan.checkView f).spec r=
    expected r (Plan.args f++[bits pos]) (accepted f r (index r pos)) := by
  change (readOnly _ _ (checkTest f pos _ _)).spec r=_
  rw [Laws.read]
  have t := test_eval (i:=pos) h (Plan.word 1) (Plan.word 0)
  unfold eval at t; rw [t]
  unfold expected; split <;> rfl
theorem check_whole (h : bounded .string r) : (Plan.check .string).spec r=
    expected r [Plan.holder .string,bits pos] (edge .string r (index r pos)) := by
  unfold Plan.check; rw [Laws.read]
  have t := source_eval (i:=pos) (by decide) h (Plan.word 1) (Plan.word 0)
  unfold eval at t; rw [t]
  unfold expected; split <;> rfl
def byteResult (s : UTF8.Octets) (len i : Nat) :=
  if i<len then some [Value.word (s i).toUInt64] else none
theorem read : (Plan.read f).spec r =
    Laws.observed r [Plan.holder f,bits pos] 1 (byteResult (bytes f r) (total f r) (index r pos)) := by
  unfold Plan.read; rw [Laws.read]
  by_cases h : index r pos<total f r <;> simp [byteResult,Plan.load,Plan.word,Diagram.eval,present,yes,no,h,fetched]
theorem read_view (h : Fits f r) : (Plan.readView f).spec r =
    Laws.observed r (Plan.args f++[bits pos]) 1 (byteResult (sequence f r) (count r) (index r pos)) := by
  unfold Plan.readView; rw [Laws.read]
  by_cases hit : index r pos<count r
  · have abs_ := h.absolute (Nat.le_of_lt hit)
    have room : index r left+index r pos<total f r := by have := h.end_; unfold count at hit; omega
    simp [byteResult,sequence,next,Plan.load,Plan.word,Diagram.eval,present,yes,hit,fetched,abs_,room,h.size]
  · simp [Diagram.eval,no,h.size,hit,byteResult]
end Views

end Vive.Core.Reference.Library.UTF8
