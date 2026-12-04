-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Packed.Admission
import ViveProofs.CoreSyntax.StorageOp.Scope
import ViveProofs.CoreSyntax.StorageOp.Fixed
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Catalog

/-! A packed operation chooses its lane width from its final
    operand. Unary operations synthesize a zero right operand. -/
namespace ViveProofs.CoreSyntax.StorageOp.Lane
open Vive.Core IR
open Check (OperandScope resolveOp)
open Arithmetic.Packed (Shape)

def Meaning (scope : OperandScope) (fn : LaneOp) (out : String) (args : List String) (op : Op) :=
  ∃ width a b dst x y, Shape fn args "0" (toString width.bits) a b ∧
    SystemOp.Typed scope out .word dst ∧ SystemOp.Word scope a x ∧ SystemOp.Word scope b y ∧
    op = .bin (.lanes fn width) dst x y

theorem checked_iff (fn : LaneOp) : resolveOp p s (fn.spelling::out::args) = .ok op ↔
    Meaning s fn out args op := by
  simp only [Arithmetic.Packed.resolve_iff,Meaning,SystemOp.typed_iff,SystemOp.word_iff]

private theorem roles (fn : LaneOp) : Fixed laneOps fn.spelling
    (if fn.unary then [.place,.word,.lane] else [.place,.word,.word,.lane]) := by
  cases fn <;> decide

private theorem valid (w : LaneWidth) : Role.lane.valid (toString w.bits) := by
  left; cases w <;> decide

theorem lexical_on (names : NamesOn s (fn.spelling::out::args)) (read : Meaning s fn out args op) :
    laneOps.accepts (fn.spelling::out::args) := by
  obtain ⟨width,a,b,_,_,_,shape,t,x,y,_⟩ := read
  apply (roles fn).accepts
  unfold Shape at shape
  split at shape <;> rename_i arity <;> simp only [arity,Bool.false_eq_true,↓reduceIte]
  · obtain ⟨rfl,_⟩ := shape
    exact ⟨(names.get _).typed t,(names.get _).word x,valid width,rfl⟩
  · cases shape
    exact ⟨(names.get _).typed t,(names.get _).word x,(names.get _).word y,valid width,rfl⟩

theorem lexical (names : Names s) (read : Meaning s fn out args op) :
    laneOps.accepts (fn.spelling::out::args) :=
  lexical_on (names.on _) read

theorem syntax_iff (r : Ebnf.StorageOp.Link g) (names : Names s) (fn : LaneOp) :
    resolveOp p s (fn.spelling::out::args) = .ok op ↔
      Ebnf.Accepts g (.ref "storage-lane-op") (fn.spelling::out::args) ∧ Meaning s fn out args op := by
  rw [checked_iff]
  have rule := r.category (ws := fn.spelling::out::args) (show laneOps ∈ sections by simp [sections,moreOps])
  exact ⟨fun h => ⟨rule.mpr (lexical names h),h⟩,And.right⟩

end ViveProofs.CoreSyntax.StorageOp.Lane
