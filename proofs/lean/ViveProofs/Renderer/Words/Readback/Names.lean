-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Packed
import ViveProofs.Text.Suffix
import ViveProofs.Grammar.Identifier

/-! Spelling and dispatch of every generated word helper. -/
namespace ViveProofs.Renderer.Words.Readback
open Vive.C.Scalar
open Grammar.Lexical (Name Initial Subsequent)
open Vive.Core.IR (WordWidth LaneWidth LaneOp)
open Vive.C (signedShiftName laneName)

private theorem reversed (text post : String) :
    text.endsWith post = post.toList.reverse.isPrefixOf text.toList.reverse := by
  rw [Bool.eq_iff_iff,Text.endsWith_iff,List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨before,h⟩
    exact ⟨before.reverse,by rw [h,List.reverse_append]⟩
  · rintro ⟨before,h⟩
    exact ⟨before.reverse,by simpa using congrArg List.reverse h.symm⟩

open Text in
private theorem back (s : String) : s.back = s.toList.reverse.head?.getD default := by
  obtain ⟨xs⟩ := s
  rcases List.eq_nil_or_concat xs with rfl | ⟨before,c,last⟩
  · rfl
  · rw [List.concat_eq_append] at last
    subst xs
    have tail : Suffix (String.mk (before ++ [c])) (width before) [c] := ⟨before,rfl,rfl⟩
    rw [String.back,String.endPos,tail.size,width_cons,width_nil,Nat.add_zero,tail.prev,tail.char]
    simp [String.toList]

private theorem lane_suffix (n : String) (op : LaneOp) (w : LaneWidth) :
    laneName n op w = n ++ ("lane_" ++ op.name) ++ ("_" ++ toString w.bits) := by
  change "" ++ n ++ "lane_" ++ op.name ++ "_" ++ toString w.bits ++ "" = _
  simp [String.append_assoc]

private theorem shift_suffix (n : String) (w : WordWidth) :
    signedShiftName n w = n ++ ("ashr" ++ toString w.bits) := by rw [signedShiftName,String.append_assoc]

private theorem lane_width (op : LaneOp) (w : LaneWidth) (n : String) :
    SignedShift.width? (laneName n op w) = none := by
  rw [lane_suffix]
  generalize n ++ ("lane_" ++ op.name) = prefix_
  simp only [SignedShift.width?,reversed,String.toList,String.data_append,List.reverse_append]
  cases w <;> rfl

private theorem shift_width (w : WordWidth) (n : String) :
    SignedShift.width? (signedShiftName n w) = some w := by
  rw [shift_suffix]
  simp only [SignedShift.width?,reversed,String.toList,String.data_append,List.reverse_append]
  cases h : n.data.reverse <;> cases w <;> rfl

theorem lane_dispatch (op : LaneOp) (w : LaneWidth) (n : String) :
    WordHelper.Kind.parse? (laneName n op w) = some (.packed op w) := by
  unfold WordHelper.Kind.parse?
  rw [lane_width,Renderer.Packed.read_name,lane_suffix,back]
  simp only [String.toList,String.data_append,List.reverse_append]
  cases w <;> rfl

theorem shift_dispatch (w : WordWidth) (n : String) :
    WordHelper.Kind.parse? (signedShiftName n w) = some (.shift w) := by
  unfold WordHelper.Kind.parse?
  rw [shift_width,shift_suffix,back]
  simp only [String.toList,String.data_append,List.reverse_append]
  cases w <;> rfl

def Prefix (p : String) := p = "" ∨ Name p

theorem Prefix.join (prefix_ : Prefix p) (suffix_ : Name s) : Name (p ++ s) := by
  rcases prefix_ with rfl | valid
  · simpa
  rcases p with ⟨_ | ⟨c,cs⟩⟩ <;> rcases s with ⟨_ | ⟨d,ds⟩⟩ <;> try contradiction
  refine ⟨valid.1,?_⟩
  intro x mem
  rcases List.mem_append.mp mem with m | m
  · exact valid.2 _ m
  · rcases List.mem_cons.mp m with rfl | m
    · exact .inl suffix_.1
    · exact suffix_.2 _ m

private instance (c : Char) : Decidable (Initial c) := by unfold Initial; infer_instance
private instance (c : Char) : Decidable (Subsequent c false) := by unfold Subsequent; infer_instance
private instance (s : String) : Decidable (Name s) := by unfold Name; split <;> infer_instance

theorem product_name : Name "vv_word_product" := by decide
theorem high_name : Name "hi" := by decide

theorem Prefix.lane (valid : Prefix n) (op : LaneOp) (w : LaneWidth) : Name (laneName n op w) := by
  rw [lane_suffix,String.append_assoc]
  apply valid.join
  cases op <;> cases w <;> decide

theorem Prefix.shift (valid : Prefix n) (w : WordWidth) : Name (signedShiftName n w) := by
  rw [shift_suffix]
  apply valid.join
  cases w <;> decide

/-- Inline names are disjoint from keywords, integer types and header intrinsics. -/
structure Named (id : String) : Prop where
  noSize : id ≠ "sizeof"
  noSelect : id ≠ "vv_select"
  noSelect32 : id ≠ "vv_select32"
  noProduct : id ≠ "vv_word_product"
  noBuiltin : Counter.builtin? id = none
  noCount : Counter.parse? id = none
  noMacro : Vive.C.Scalar.Parser.macroType? id = none
  noType : CType.parse? id = none

theorem named (ok : WordHelper.Kind.parse? id_ = some fn) : Named id_ := by
  have seen : (SignedShift.width? id_).isSome || (Vive.C.Scalar.Packed.parse? id_).isSome := by
    cases hs : SignedShift.width? id_
    · cases hp : Vive.C.Scalar.Packed.parse? id_
      · unfold WordHelper.Kind.parse? at ok
        rw [hs,hp] at ok
        cases digit : id_.back.isDigit <;> simp [digit,guard] at ok
      · rfl
    · rfl
  simp only [SignedShift.width?,reversed] at seen
  constructor
  · rintro rfl; contradiction
  · rintro rfl; contradiction
  · rintro rfl; contradiction
  · rintro rfl; contradiction
  · unfold Counter.builtin?
    split <;> first | rfl | contradiction
  · unfold Counter.parse?
    split <;> first | rfl | contradiction
  · unfold Vive.C.Scalar.Parser.macroType?
    split <;> first | rfl | contradiction
  · unfold CType.parse?
    split <;> first | rfl | contradiction

end ViveProofs.Renderer.Words.Readback
