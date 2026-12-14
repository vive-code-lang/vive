-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Opcode
import ViveProofs.CoreSyntax.StorageOp.Integer.Generic
import ViveProofs.CoreSyntax.StorageOp.Integer.Opcode
import ViveProofs.CoreSyntax.StorageOp.Fixed
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Catalog

/-! The integer dispatcher selects exactly the specified
    opcode, destination and input operands. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core
open Check (resolveOp)

theorem checked_iff (fn : IntFn) : resolveOp p s (spelling fn::out::args) = .ok op ↔
    Accepted s fn out args op := by
  have group : Vive.Source.StorageOp.group? (spelling fn) = some .integer := by cases fn <;> rfl
  simp only [resolveOp,List.headD_cons,group,parse_iff.mpr (rfl : spelling fn = spelling fn),bind_pure,typed_iff]

private theorem roles (fn : IntFn) : Fixed integerOps (spelling fn)
    (if fn.unary then [.place,.integer] else [.place,.integer,.integer]) := by
  cases fn <;> decide

theorem lexical_on (names : NamesOn s (spelling fn::out::args)) (read : Accepted s fn out args op) :
    integerOps.accepts (spelling fn::out::args) := by
  rcases read with read | ⟨_,i,_,_,target,_,_,_,_,count,inputs,_⟩
  case inr =>
    apply (roles fn).accepts
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_,_⟩⟩⟩ <;> cases h : fn.unary <;> simp [h] at count
    · exact ⟨(names.get out) i target, inputs.valid a (by simp) (names.get _), rfl⟩
    · exact ⟨(names.get out) i target, inputs.valid a (by simp) (names.get _),
        inputs.valid b (by simp) (names.get _), rfl⟩
  rcases read with ⟨i,_,_,_,target,_,_,_,_,shape⟩ | cast
  case inr =>
    obtain ⟨i,_,name,_,_,rfl,rfl,target,_,_,typed,_⟩ := cast
    apply (roles .cast).accepts
    exact ⟨(names.get out) i target,.inl (.inl ((names.get name).typed typed)),rfl⟩
  apply (roles fn).accepts
  unfold Arguments at shape
  split at shape <;> rename_i arity <;> simp only [arity,Bool.false_eq_true,↓reduceIte]
  · obtain ⟨_,rfl,_,x,_⟩ := shape
    exact ⟨(names.get out) i target,Input.valid_on (names.get _) x,rfl⟩
  · obtain ⟨_,_,rfl,_,_,x,y,_⟩ := shape
    exact ⟨(names.get out) i target,Input.valid_on (names.get _) x,RightInput.valid_on (names.get _) y,rfl⟩

theorem lexical (names : Names s) (read : Accepted s fn out args op) :
    integerOps.accepts (spelling fn::out::args) :=
  lexical_on (names.on _) read

theorem syntax_iff (r : Ebnf.StorageOp.Link g) (names : Names s) (fn : IntFn) :
    resolveOp p s (spelling fn::out::args) = .ok op ↔
      Ebnf.Accepts g (.ref "storage-integer-op") (spelling fn::out::args) ∧ Accepted s fn out args op := by
  rw [checked_iff]
  have rule := r.category (ws := spelling fn::out::args) (show integerOps ∈ sections by simp [sections,moreOps])
  exact ⟨fun h => ⟨rule.mpr (lexical names h),h⟩,And.right⟩

end ViveProofs.CoreSyntax.StorageOp.Integer
