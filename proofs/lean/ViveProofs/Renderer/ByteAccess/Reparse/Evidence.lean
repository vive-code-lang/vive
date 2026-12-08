-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Reparse.Block
import ViveProofs.Renderer.ByteAccess.Instruction

/-! Preflight flags in the emitted instruction have generated
    identifiers and the checked and parsed modes coincide. -/
namespace ViveProofs.Renderer.ByteAccess.Reparse
open Vive.C.Scalar (Token Tokens Expr Place)
open Renderer.Operands (Valid ObjectCode WordCode)

open Vive.C.Views (Transfer)
open Vive.Core
open Native (AccessBounds GuardedAccess)

def classify : AccessBounds → Transfer.Bounds
  | .checked => .checked
  | .proved => .omitted
  | .preflight name_ => .preflight name_

@[simp] theorem classified (b : AccessBounds) : Parsing.mode (classify b) = b := by cases b <;> rfl

private theorem origin {p : CheckedProc} (h : Native.GuardedAccess.Origin p known pc flag cursor)
    (name_ : flag = some s) : Valid s := by
  cases h <;> try contradiction
  cases Option.some.inj name_
  unfold Native.GuardedAccess.spanFlag
  simp only [show ∀ s : String, toString s = s from fun _ => rfl,String.append_empty]
  exact Operands.numbered (by decide) _

theorem flag_ok {q : Optimizer.Procedure} {gate : Option (GuardedAccess q.proc q.elisions.descriptors)} :
    FlagName (classify (Native.GuardedAccess.resolve q pc op body gate).1) := by
  unfold Native.GuardedAccess.resolve
  split
  · trivial
  dsimp only
  cases hold : gate.filter (·.pc == pc) with
  | none =>
    cases q.inBounds pc body <;> trivial
  | some g =>
    cases hit : g.flag with
    | none => simp [AccessBounds.of,hit,FlagName,classify]
    | some name_ =>
      have good := origin g.origin hit
      cases q.inBounds pc body <;> simp [AccessBounds.of,hit,FlagName,classify,good]

theorem logical (p : Optimizer.Procedure) (pc : Nat) (l : ByteLayout) :
    (p.readField pc l).logical = l := by
  unfold Optimizer.Procedure.readField
  split
  · rfl
  · exact p.bitDemand.read_logical pc l

theorem byte_plan (i : Native.ByteAccess.Index) (p : Optimizer.Procedure) (pc : Nat) :
    readPlan i (p.readField pc .u8) false = .inlineByte (need i.bounds) := by
  rw [readPlan,logical]; rfl

def readChecks (bounds : AccessBounds) : Transfer.Checks := ⟨classify bounds,false⟩
def writeChecks (bounds : AccessBounds) (fits : Bool) : Transfer.Checks := ⟨classify bounds,!fits⟩

@[simp] theorem guards_read (b : AccessBounds) : guards (readChecks b) = need b := by
  simp [guards,readChecks,byte]

@[simp] theorem guards_write (b : AccessBounds) (fits : Bool) :
    guards (writeChecks b fits) = need b ++ byte fits := by
  simp [guards,writeChecks]

theorem block_read (i : Native.ByteAccess.Index) : Parsing.block (readChecks i.bounds) = readPlan i (.full .u8) false := by
  change Block.inlineByte (guards _) = _
  rw [guards_read]; rfl

theorem block_write (i : Native.ByteAccess.Index) (fits : Bool) :
    Parsing.block (writeChecks i.bounds fits) = writePlan i .u8 fits := by
  change Block.inlineByte (guards _) = _
  rw [guards_write]; rfl

end ViveProofs.Renderer.ByteAccess.Reparse
