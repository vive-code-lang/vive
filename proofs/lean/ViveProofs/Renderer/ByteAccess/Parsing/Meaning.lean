-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Parsing.Sequence
import ViveProofs.Renderer.ByteAccess.Parsing.Numbers
import ViveProofs.Renderer.ByteAccess.Program

/-! From the parsed C branch to the guard of the byte-access
    block under a scalar lookup supplying the operand values. -/
namespace ViveProofs.Renderer.ByteAccess.Parsing
open Vive.C
open Scalar (Expr Place Tokens)
open Views.Transfer

open Scalar (Lookup truth)
open Vive.Core.Native (AccessBounds)

def mode : Bounds → AccessBounds
  | .omitted => .proved
  | .checked => .checked
  | .preflight flag => .preflight flag

def block (c : Checks) := Block.inlineByte (need (mode c.bounds) ++ byte (!c.size))

structure Bindings (op : Operands) (b : Bounds) (get : Lookup) (input : Inputs) : Prop where
  index : Word get op.index input.pos
  length : Word get (.load (.outer (.field op.view "len"))) input.length
  value : ∀ {x}, op.action = .store x → Word get x input.value
  flag : ∀ {s}, b = .preflight s → Flag get (.load (.outer (.name s))) (input.flags s)

variable {get : Lookup}

private theorem Extent.eval (test : Extent op condition b) (bind : Bindings op b get input) :
    Renderer.Test get condition ((need (mode b)).all (ByteAccess.Test.eval input)) := by
  have room := Word.lt bind.index bind.length
  cases test with
  | checked => simpa [need,mode,ByteAccess.Test.eval] using room
  | conditional flag => simpa [need,mode,ByteAccess.Test.eval] using Flag.or (bind.flag rfl) room

private theorem Conditions.eval (test : Conditions op (some condition) c) (bind : Bindings op c.bounds get input) :
    Renderer.Test get condition ((block c).permits input) := by
  cases test with
  | room r => simpa [block,Block.permits,byte] using r.eval bind
  | width written => simpa [block,Block.permits,byte,mode,need,ByteAccess.Test.eval] using (bind.value written).bound
  | both r written =>
    simpa [block,Block.permits,byte,ByteAccess.Test.eval] using eval_and (r.eval bind) ((bind.value written).bound)

/-- Evaluate the actual negated C expression. A nonzero result
    branches to the failure label before the assignment. -/
def proceeds (get : Lookup) : Option Expr → Option Bool
  | none => some true
  | some condition => ((Expr.unary .logicalNot condition).eval get).map (·.val == 0)

theorem Conditions.proceeds (test : Conditions op guard_ c) (bind : Bindings op c.bounds get input) :
    proceeds get guard_ = some ((block c).permits input) := by
  cases guard_ with
  | none => cases test; rfl
  | some cond_ =>
    have t := test.eval bind
    unfold Renderer.Test at t
    rw [Parsing.proceeds,Expr.eval,t]
    cases (block c).permits input <;> rfl

theorem Parsed.branch (p : Parsed ts t after) (env : Bindings t.toOperands t.checks.bounds get input) :
    ∃ guard_ first, Preamble ts guard_ first ∧ t.failure = guard_.map Prod.snd ∧
      proceeds get (guard_.map Prod.fst) = some ((block t.checks).permits input) := by
  cases p with
  | transfer start _ _ test => exact ⟨_,_,start,rfl,test.proceeds env⟩

def continuation (t : Views.Transfer) (ok : Bool) := if ok then some t.success else t.failure

theorem Parsed.continuation (p : Parsed ts t after) :
    (continuation t ((block t.checks).permits input)).isSome = true := by
  by_cases h : (block t.checks).permits input
  · simp [Parsing.continuation,h]
  · simp only [Parsing.continuation,if_neg h,Option.isSome_iff_ne_none]
    intro absent
    rw [p.failure.mp absent] at h
    exact h rfl

end ViveProofs.Renderer.ByteAccess.Parsing
