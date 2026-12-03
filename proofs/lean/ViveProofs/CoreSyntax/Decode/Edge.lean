-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Continuation
import ViveProofs.CoreSyntax.Header.Clauses

/-! VC-003. Resolve the success and refusal destinations of a Core
    operation. Fallthrough and label lookup are parameters supplied by
    the enclosing body. A single arrow target belongs to a call.
    The reserved refusal label requires a fallible operation. -/
namespace ViveProofs.CoreSyntax.Decode
open Vive.Core
open Check (Continuation refusalLabel)

def Callable (op : Op) := ∃ callee types args windows, op = .call callee types args windows

inductive Edge (label : String → Nat → Prop) (next : Nat → Prop) (op : Op) :
    Continuation → Nat → Nat → Prop where
  | straight (total : op.canTakeFailure = false) (ok : next pc) : Edge label next op .next pc pc
  | target (call : Callable op) (ok : label dest pc) : Edge label next op (.target dest) pc pc
  | branch (ok : label yes left) (err : label no right) : Edge label next op (.branch yes no) left right
  | otherwise (allowed : dest = refusalLabel → op.mayFail) (ok : next left) (err : label dest right) :
      Edge label next op (.otherwise dest) left right
  | propagate (fallible : op.mayFail) (ok : next left) (err : label refusalLabel right) :
      Edge label next op .propagate left right

private theorem allowed_iff (dest : String) (op : Op) :
    (dest == refusalLabel && !op.mayFail) = false ↔ (dest = refusalLabel → op.mayFail) := by
  cases op.mayFail <;> simp

theorem edge_iff (edge : Continuation) :
    edge.resolve op label next = .ok ins ↔ ∃ left right,
      Edge (fun n pc => label n = .ok pc) (fun pc => next = .ok pc) op edge left right ∧
        ins = .step op left right := by
  constructor
  · intro read
    cases edge <;> simp only [Continuation.resolve,pure_bind] at read
    case next =>
      cases h : op.canTakeFailure <;> rw [h] at read
      · obtain ⟨pc,ok,eq⟩ := Result.bind_ok read
        cases eq
        exact ⟨_,_,.straight h ok,rfl⟩
      · cases read
    case target name =>
      split at read
      · obtain ⟨pc,hit,eq⟩ := Result.bind_ok read
        cases eq
        exact ⟨_,_,.target ⟨_,_,_,_,rfl⟩ hit,rfl⟩
      · cases read
    case branch yes no =>
      obtain ⟨left,ok,rest⟩ := Result.bind_ok read
      obtain ⟨right,err,eq⟩ := Result.bind_ok rest
      cases eq
      exact ⟨_,_,.branch ok err,rfl⟩
    case otherwise dest =>
      cases permitted : dest == refusalLabel && !op.mayFail <;> rw [permitted] at read
      · obtain ⟨left,ok,rest⟩ := Result.bind_ok read
        obtain ⟨right,err,eq⟩ := Result.bind_ok rest
        cases eq
        exact ⟨_,_,.otherwise ((allowed_iff ..).mp permitted) ok err,rfl⟩
      · cases read
    case propagate =>
      cases h : op.mayFail <;> rw [h] at read
      · cases read
      · obtain ⟨left,ok,rest⟩ := Result.bind_ok read
        obtain ⟨right,err,eq⟩ := Result.bind_ok rest
        cases eq
        exact ⟨_,_,.propagate h ok err,rfl⟩
  · rintro ⟨_,_,path,rfl⟩
    cases path with
    | straight total ok => simp [Continuation.resolve,total,ok,pure,Except.pure,bind,Except.bind]
    | target call ok =>
      obtain ⟨_,_,_,_,rfl⟩ := call
      simp [Continuation.resolve,ok,pure,Except.pure,bind,Except.bind]
    | branch ok err => simp [Continuation.resolve,ok,err,pure,Except.pure,bind,Except.bind]
    | otherwise permitted ok err =>
      simp [Continuation.resolve,(allowed_iff ..).mpr permitted,ok,err,pure,Except.pure,bind,Except.bind]
    | propagate fallible ok err =>
      simp [Continuation.resolve,fallible,ok,err,pure,Except.pure,bind,Except.bind]

theorem Edge.bounded (e : Edge label next op edge left right)
    (named : ∀ n pc, label n pc → pc < limit) (fallthrough : ∀ pc, next pc → pc < limit) :
    left < limit ∧ right < limit := by
  cases e with
  | straight _ hit => exact ⟨fallthrough _ hit,fallthrough _ hit⟩
  | target _ hit => exact ⟨named _ _ hit,named _ _ hit⟩
  | branch yes no => exact ⟨named _ _ yes,named _ _ no⟩
  | otherwise _ yes no | propagate _ yes no => exact ⟨fallthrough _ yes,named _ _ no⟩

end ViveProofs.CoreSyntax.Decode
