-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import ViveProofs.Renderer.Exchange.Projection

/-! Each optional array operation supplies the complete effect of its
Core instruction, including both status and the original ledger. -/
namespace ViveProofs.Renderer.Exchange
open Vive Core Core.Reference Compiler.Optimization.Exchange

private theorem buffer (r : liveAt slots i = .ok (.buffer n cells)) : readBuffer slots i = .ok (n,cells) := by
  simp [readBuffer,r,bind,Except.bind,pure,Except.pure]

theorem runSwap (r : liveAt s i = .ok (.buffer cap xs)) (l : readArg s a = .ok x) (h : readArg s b = .ok y) :
    runOp p s m (.swap i a b) = .ok (effect ⟨i,.swap a b⟩ s m
      ((IndexedBuffer.swap xs x.toNat y.toNat).map (updated cap))) := by
  simp only [runOp,buffer r,l,h,bind,Except.bind]
  cases IndexedBuffer.swap xs x.toNat y.toNat <;> rfl

theorem runReverse (r : liveAt s i = .ok (.buffer cap xs)) (l : readArg s a = .ok x) (h : readArg s b = .ok y) :
    runOp p s m (.reverseRange i a b) = .ok (effect ⟨i,.reverse a b⟩ s m
      ((IndexedBuffer.reverseRange xs x.toNat y.toNat).map (updated cap))) := by
  rw [reverseRange_at r l h]
  cases IndexedBuffer.reverseRange xs x.toNat y.toNat <;> rfl

theorem runExchange (r : liveAt s i = .ok (root cap xs)) (l : readArg s a = .ok x) (v : liveAt s k = .ok y) :
    runOp p s m (.exchange i a k) = .ok (effect ⟨i,.exchange a k⟩ s m
      ((IndexedBuffer.exchange xs x.toNat y).map (exchanged cap))) := by
  cases cap with
  | some cap =>
    simp only [root] at r
    simp only [runOp,r,buffer r,l,v,bind,Except.bind]
    cases IndexedBuffer.exchange xs x.toNat y with
    | none => rfl
    | some pair => cases pair; rfl
  | none =>
    simp only [root] at r
    simp only [runOp,r,l,v,bind,Except.bind]
    unfold IndexedBuffer.exchange
    by_cases ok : x.toNat < xs.size
    · simp [ok,effect,install,exchanged,root,Move.other,pure,Except.pure]
    · simp [ok,getElem?_neg xs x.toNat ok,effect,pure,Except.pure]

theorem runMember (r : liveAt s i = .ok (.indexed n rows)) (l : readArg s a = .ok x) (v : liveAt s k = .ok y) :
    runOp p s m (.exchangeField i a f k) = .ok (effect ⟨i,.member a f k⟩ s m
      ((C.Exchange.edit rows x.toNat f y).map (edited n))) := by
  have dest : readIndexed s i = .ok (n,rows) := by simp [readIndexed,r,bind,Except.bind,pure,Except.pure]
  simp only [runOp,dest,l,v,bind,Except.bind,C.Exchange.edit]
  cases rows[x.toNat]?.join with
  | none => rfl
  | some val => cases val <;> rfl

end ViveProofs.Renderer.Exchange
