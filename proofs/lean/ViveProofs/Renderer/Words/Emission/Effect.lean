-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Emission.Choice
import ViveProofs.Renderer.Words.Formula

/-! Physical word stores and the corresponding single Reference step. -/
namespace ViveProofs.Renderer.Words.Emission
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open ScalarC.Workers (Formula wordBinary)
open ScalarC (homes)
open Vive.C (label)

def fragment (args : ScalarC.Operands) (f : Bin) (yes : Nat) : Fragment :=
  ⟨[],[.assign (.outer args.dst) (wordBinary f args.left args.right)],label yes⟩

variable {store : Store} {addr : Address} {args : ScalarC.Operands} {h : ScalarC.Homes}
variable {result : UInt64}
variable {q : CheckedProc} {slots : Slots} {pc dst yes no : Nat} {x y : Arg} {f : Bin}

theorem stores (link : h.operands x y dst = some args)
    (live : OperandValues h ((State.enter [] store).lookup addr) slots (.binary f x y))
    (dst_ : Writable store addr args.dst IntDomain.word.rep)
    (got : value slots (.binary f x y) = .ok result) :
    (fragment args f yes).exec addr store =
      some ⟨label yes,written store addr args.dst IntDomain.word.rep result.toNat⟩ := by
  obtain ⟨left,right,_⟩ := Renderer.operands link
  have target_ : (Formula.binary f x y).targetAt h = some (wordBinary f args.left args.right) := by
    simp [Formula.targetAt,left,right]
  obtain ⟨ty,term⟩ := formula_eval_of live target_ got
  unfold Eval at term
  have write_ := write_outer (s := State.enter [] store) dst_ (word_range result)
  rw [fragment,Fragment.exec_specified,execute_cons,Action.exec,term]
  change ((State.enter [] store).write addr (.outer args.dst) result.toNat >>= _) = _
  rw [write_]
  rfl

end ViveProofs.Renderer.Words.Emission
