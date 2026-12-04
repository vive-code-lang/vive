-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Rectangle.State

/-! Resolve scalar operands and expressions from the current
    point's symbolic values, with modular C arithmetic. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle
open Workers (WordVal)
variable {vars : Vars} {q : Plan} {j : Job} {s : Slots} {x : Point} {orig : Heap} {env : C.Views.Rectangle.Env}

private theorem plus (a b : Linear) : (a.add b).index x = a.index x + b.index x := by
  simp only [Linear.add,Linear.index,Nat.mul_add];omega

private theorem mul (a : Linear) : (a.scale k).index x = a.index x * k := by
  simp [Linear.scale,Linear.index,Nat.add_mul,Nat.mul_assoc]

variable (v : Aligned q j orig x env s)
include v
private theorem operand_ {i : C.Views.Mapping.Facts.Input} (h : C.Views.Rectangle.operand vars env i = some b) :
    WordVal (lookup vars s) i.term (AtomVal q j orig x b) := by
  cases i with
  | literal k => cases h; simpa [AtomVal,Linear.index,Linear.constant,C.Views.Mapping.Facts.Input.term] using Mapping.literal (get:=lookup vars s) k
  | cell loc =>
    obtain ⟨i,hit,read⟩ := Option.bind_eq_some.mp h
    exact cell hit (v _ _ read)

private theorem formula {f : C.Views.Mapping.Facts.Formula} (h : C.Views.Rectangle.infer vars env f = some b) :
    WordVal (lookup vars s) f.term (AtomVal q j orig x b) := by
  cases f with
  | read i => exact operand_ v h
  | binary op x y =>
    cases op with
    | lowMask => contradiction
    | full op =>
      obtain ⟨a,left,rest⟩ := Option.bind_eq_some.mp h
      obtain ⟨b,right,done⟩ := Option.bind_eq_some.mp rest
      have l := operand_ v left
      have r := operand_ v right
      unfold C.Views.Rectangle.binary at done
      split at done
      · cases done
        simp only [AtomVal,plus,UInt64.ofNat_add]
        exact (eval_binary _ l r).trans (Words.add ..)
      · cases done
        simp only [AtomVal,Linear.index,Nat.mul_zero,Nat.zero_add] at r
        simp only [AtomVal,mul,UInt64.ofNat_mul]
        exact (eval_binary _ l r).trans (Words.mul ..)
      · cases done
        simp only [AtomVal,Linear.index,Nat.mul_zero,Nat.zero_add] at r
        exact (eval_binary _ l r).trans (Words.band ..)
      · contradiction

theorem analyze_ok (h : C.Views.Rectangle.analyze vars env expr = some b) :
    WordVal (lookup vars s) expr (AtomVal q j orig x b) := by
  unfold C.Views.Rectangle.analyze at h
  split at h
  · obtain ⟨i,pos,seen⟩ := Option.bind_eq_some.mp h
    have read := numberCell pos (v _ _ seen)
    unfold WordVal Eval
    rw [C.Scalar.Expr.eval,read]
    simp [C.Scalar.converted,Workers.word_cast]
  · obtain ⟨f,_,seen⟩ := Option.bind_eq_some.mp h
    exact f.property ▸ formula v seen

end ViveProofs.Renderer.Views.Rectangle
