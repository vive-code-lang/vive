-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Integer.Input
import ViveProofs.CoreSyntax.StorageOp.Args

/-! The source operand list of an integer operation is unary
    or binary. For a unary operation the graph supplies zero
    in the second position. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core
open Check (OperandScope integerArguments rightOperand)

/-- A count takes the type of its own slot. A literal gets the full
    signed or unsigned range according to its spelling. -/
def CountType (s : OperandScope) (text : String) (t : Ty) :=
  (∃ i, Candidate s text i ∧ (s.slot i).ty = t) ∨
    (¬∃ i, Candidate s text i) ∧ (if text.startsWith "-" then .integer (.structural (.full ⟨true,.u64⟩)) else Ty.word) = t

theorem count_iff : (s : OperandScope).countType text = t ↔ CountType s text t := by
  simp only [OperandScope.countType,CountType,←candidate_iff]
  cases s.integerRegister? text <;> simp
  rfl

def RightInput (s : OperandScope) (fn : IntFn) (t : Ty) (src : IntDomain) (b : String) (y : Arg) :=
  if fn.shifts then ∃ k d, CountType s b k ∧ Domain k d ∧ Input s k d false b y
  else Input s t src false b y

private theorem right_iff : rightOperand s fn t src b = .ok y ↔ RightInput s fn t src b y := by
  unfold rightOperand RightInput
  split <;> simp [Header.bind_iff,domain_iff,input_iff,←count_iff]

theorem RightInput.valid_on (names : Named s b) (read : RightInput s fn t src b y) : Role.integer.valid b := by
  unfold RightInput at read
  split at read
  · obtain ⟨_,_,_,_,input⟩ := read
    exact Input.valid_on names input
  exact Input.valid_on names read

def Arguments (fn : IntFn) (s : OperandScope) (t : Ty) (src : IntDomain)
    (ws : List String) (build : Arg → Arg → Op) (op : Op) :=
  let read := Input s t src (fn == .set)
  if fn.unary then ∃ a, ws = [a] ∧ Args.one (build · (.lit 0)) (read a) op
  else ∃ a b, ws = [a,b] ∧ Args.two build (read a) (RightInput s fn t src b) op

theorem arguments_iff :
    (ws.length = (if fn.unary then 1 else 2) ∧
      ∃ values, integerArguments s fn t src ws = .ok values ∧
        build values.1 values.2 = op) ↔ Arguments fn s t src ws build op := by
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨_,_⟩⟩⟩ <;> cases h : fn.unary <;>
    simp [Arguments,h,integerArguments,Header.bind_iff,input_iff,right_iff,Args.one,Args.two,pure,Except.pure,
      exists_and_right,exists_and_left,List.head!,and_assoc]
  exact ⟨fun ⟨_,_,⟨x,v,rfl,rfl⟩,e⟩ => ⟨x,v,e⟩,fun ⟨x,v,e⟩ => ⟨x,.lit 0,⟨x,v,rfl,rfl⟩,e⟩⟩

end ViveProofs.CoreSyntax.StorageOp.Integer
