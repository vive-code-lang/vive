-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Integer.Resolution
import ViveProofs.CoreSyntax.StorageOp.Integer.Opcode
import ViveProofs.CoreSyntax.StorageOp.Fixed
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Catalog

/-! The integer dispatcher selects exactly the specified
    opcode, destination and input operands. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core
open Check (resolveOp)

theorem checked_iff (fn : IntFn) : resolveOp p s (spelling fn::out::args) = .ok op ↔
    Meaning s fn out args op := by
  simp only [resolveOp,parse_iff.mpr (rfl : spelling fn = spelling fn),bind_pure,resolve_iff]

private theorem roles (fn : IntFn) : Fixed integerOps (spelling fn)
    (if fn.unary then [.place,.integer] else [.place,.integer,.integer]) := by
  cases fn <;> decide

theorem lexical (names : Names s) (read : Meaning s fn out args op) :
    integerOps.accepts (spelling fn::out::args) := by
  obtain ⟨i,_,_,_,target,_,_,_,_,shape⟩ := read
  apply (roles fn).accepts
  unfold Arguments at shape
  split at shape <;> rename_i arity <;> simp only [arity,Bool.false_eq_true,↓reduceIte]
  · obtain ⟨_,rfl,_,x,_⟩ := shape
    exact ⟨names _ i target,Input.valid names x,rfl⟩
  · obtain ⟨_,_,rfl,_,_,x,y,_⟩ := shape
    exact ⟨names _ i target,Input.valid names x,Input.valid names y,rfl⟩

theorem syntax_iff (r : Ebnf.StorageOp.Link g) (names : Names s) (fn : IntFn) :
    resolveOp p s (spelling fn::out::args) = .ok op ↔
      Ebnf.Accepts g (.ref "storage-integer-op") (spelling fn::out::args) ∧ Meaning s fn out args op := by
  rw [checked_iff]
  have rule := r.category (ws := spelling fn::out::args) (show integerOps ∈ sections by simp [sections,moreOps])
  exact ⟨fun h => ⟨rule.mpr (lexical names h),h⟩,And.right⟩

end ViveProofs.CoreSyntax.StorageOp.Integer
