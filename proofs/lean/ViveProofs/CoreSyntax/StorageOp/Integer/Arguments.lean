-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Integer.Input
import ViveProofs.CoreSyntax.StorageOp.Args

/-! The source operand list of an integer operation is unary
    or binary. For a unary operation the graph supplies zero
    in the second position. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core
open Check (integerOperand OperandScope)

def Arguments (fn : IntFn) (s : OperandScope) (t : Ty) (src : IntDomain)
    (ws : List String) (build : Arg → Arg → Op) (op : Op) :=
  let read := Input s t src (fn == .set)
  if fn.unary then ∃ a, ws = [a] ∧ Args.one (build · (.lit 0)) (read a) op
  else ∃ a b, ws = [a,b] ∧ Args.two build (read a) (read b) op

theorem arguments_iff :
    (ws.length = (if fn.unary then 1 else 2) ∧
      ∃ values, ws.mapM (integerOperand s t src (fn == .set)) = .ok values ∧
        build values.head! (values[1]?.getD (.lit 0)) = op) ↔ Arguments fn s t src ws build op := by
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨_,_⟩⟩⟩ <;> cases h : fn.unary <;>
    simp [Arguments,h,List.mapM_cons,Header.bind_iff,input_iff,Args.one,Args.two,pure,Except.pure,
      exists_and_right,exists_and_left,List.head!,and_assoc]
  · exact ⟨fun ⟨_,⟨x,v,rfl⟩,e⟩ => ⟨x,v,e⟩,fun ⟨x,v,e⟩ => ⟨[x],⟨x,v,rfl⟩,e⟩⟩
  · exact ⟨fun ⟨_,⟨x,v,y,w,rfl⟩,e⟩ => ⟨x,v,y,w,e⟩,fun ⟨x,v,y,w,e⟩ => ⟨[x,y],⟨x,v,y,w,rfl⟩,e⟩⟩

end ViveProofs.CoreSyntax.StorageOp.Integer
