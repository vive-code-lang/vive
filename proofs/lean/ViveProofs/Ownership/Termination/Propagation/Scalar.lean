-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Effects

/-!
# Constant propagation on scalar instructions

Tests and updates whose operands are known have their
precise reference effect. Unknown arithmetic remains
unconstrained. Conditional selection requires the value
of only its selected arm.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

def value? : Fact → Option UInt64 | .word w => some w | _ => none

def argument (s : Store) : Arg → Option UInt64 | .lit v => some v | .reg i => value? s[i]!

theorem Holds.value (h : Holds p (some v)) (known : value? p = some x) : v = .word x := by
  cases h <;> cases known; rfl

theorem Fits.known (fit : Fits s t) (read : readArg t a = .ok v) (h : argument s a = some w) : v = w := by
  cases a with
  | lit n => cases Except.ok.inj read; exact Option.some.inj h
  | reg i =>
    obtain ⟨_,seen,got⟩ := Result.bind_ok read
    have eq := (fit.read seen).value h
    cases eq
    exact (Except.ok.inj got).symm

def scalar : Reader
  | s,.set i a => do
    let ⟨v,h⟩ ← (argument s a).attach
    return certain s _ true (s.set! i (.word v)) (by
      intro slots _ _ _ fit raw
      obtain ⟨x,r,out⟩ := Result.bind_ok raw
      cases fit.known r h
      cases Except.ok.inj out
      exact ⟨rfl,fit.set .word _⟩)
  | s,.bin fn i a b => do
    let ⟨v,h⟩ ← (argument s a).attach
    let ⟨w,k⟩ ← (argument s b).attach
    return certain s _ true (s.set! i (.word (fn.eval v w))) (by
      intro slots _ _ _ fit raw
      obtain ⟨x,r,raw⟩ := Result.bind_ok raw
      obtain ⟨z,t,out⟩ := Result.bind_ok raw
      cases fit.known r h
      cases fit.known t k
      cases Except.ok.inj out
      exact ⟨rfl,fit.set .word _⟩)
  | s,.cmp cmp a b => do
    let ⟨v,h⟩ ← (argument s a).attach
    let ⟨w,k⟩ ← (argument s b).attach
    return certain s _ (cmp.eval v w) s (by
      intro slots _ _ _ fit raw
      obtain ⟨x,r,raw⟩ := Result.bind_ok raw
      obtain ⟨z,t,out⟩ := Result.bind_ok raw
      cases fit.known r h
      cases fit.known t k
      cases Except.ok.inj out
      exact ⟨rfl,fit⟩)
  | s,.select cmp i a b y n => do
    let ⟨v,h⟩ ← (argument s a).attach
    let ⟨w,k⟩ ← (argument s b).attach
    let ⟨val,top⟩ ← (argument s (if cmp.eval v w then y else n)).attach
    return certain s _ true (s.set! i (.word val)) (by
      intro slots _ _ _ fit raw
      obtain ⟨x,r,raw⟩ := Result.bind_ok raw
      obtain ⟨z,t,raw⟩ := Result.bind_ok raw
      cases fit.known r h
      cases fit.known t k
      obtain ⟨f,u,out⟩ := Result.bind_ok raw
      cases fit.known u top
      cases Except.ok.inj out
      exact ⟨rfl,fit.set .word _⟩)
  | _,_ => none

end ViveProofs.Ownership.Termination.Propagation
