-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Reparse.Instruction
import ViveProofs.Renderer.ByteAccess.Evidence

/-! Reparsed direct C transfers take the same edge and have
    the exact byte effect of the reference instruction. -/
namespace ViveProofs.Renderer.ByteAccess.Reparse
open Vive.C.Scalar (Token Tokens Expr Place)
open Renderer.Operands (Valid ObjectCode WordCode)

open Vive.C.Views (Transfer)
open Vive.C (label)
open Vive.Core Reference
open Native (Emitter)
open Native.ByteAccess (Index)
open Renderer.Statement (plain)
open Parsing (block continuation)

private theorem edge (op : Transfer.Operands) (checks : Transfer.Checks) (yes no : Nat) (input : Inputs) :
    let ok := (block checks).permits input
    continuation (expected op checks yes no) ok = some (if ok then label yes else label no) := by
  dsimp only
  by_cases taken : (block checks).permits input
  · simp [taken,continuation,expected]
  have active : (guards checks).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro empty
    apply taken
    change (guards checks).all (Test.eval input)
    rw [List.isEmpty_iff.mp empty]
    rfl
  simp [taken,continuation,expected,active]

theorem ReadHome.program (h : ReadHome e dst src i yes no t) :
    block t.checks = readPlan i (.full .u8) false := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h
  exact block_read i

theorem WriteHome.program (h : WriteHome e dst i val fits yes no t) :
    block t.checks = writePlan i .u8 fits := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact block_write i fits

def Edge (t : Transfer) (input : Inputs) (yes no : Nat) :=
  let ok := (block t.checks).permits input
  continuation t ok = some (if ok then label yes else label no)

theorem ReadHome.edge (h : ReadHome e dst src i yes no t) : Edge t input yes no := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h
  exact Reparse.edge ..

theorem WriteHome.edge (h : WriteHome e dst i val fits yes no t) : Edge t input yes no := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact Reparse.edge ..

/-- The actual emitted C statement reparses to a transfer whose
    operand homes, length test, selected label, safety and observed
    byte agree with the source instruction on every host. -/
theorem load {e : Emitter} (reach : Justified e.toProcedure pc body s)
    (made : Native.Instructions.emitOp e plans pc (.byteLoad dst src idx .u8) yes no body none fp win = .ok stmt)
    (len : input.length.toNat = view.length) (base : readByteView s src = .ok view)
    (backed : CopyBytes.Backed m view) (position : readArg s idx = .ok input.pos) :
    ∃ t, Recognized (plain uses stmt) t ∧ ReadHome e dst src (index e pc (.byteLoad dst src idx .u8) idx body none) yes no t ∧
      Edge t input yes no ∧ ∀ host, (block t.checks).Safe host input view m ∧
        runOp policy s m (.byteLoad dst src idx .u8) =
          .ok (loaded dst s m ((block t.checks).load host input view m)) := by
  let i := index e pc (.byteLoad dst src idx .u8) idx body none
  have bounds : BoundsOK input i.bounds .u8 := reach.guard rfl len base position
  obtain ⟨t,parse,home⟩ := read (uses := uses) made
  refine ⟨t,parse,home,home.edge,fun host => ?_⟩
  rw [home.program]
  exact ⟨read_safe len backed (Nat.zero_lt_succ 63) (addresses_of_read position) bounds,
    run_load (i := i) len base position bounds⟩

/-- The verified readback identifies the stored value and byte
    destination. At a short range or oversized value the failure
    edge commits no update. -/
theorem store {e : Emitter} (reach : Justified e.toProcedure pc body s)
    (made : Native.Instructions.emitOp e plans pc (.byteStore dst idx val .u8) yes no body none fp win = .ok stmt)
    (len : input.length.toNat = view.length) (base : readByteView s dst = .ok view) (backed : CopyBytes.Backed m view)
    (position : readArg s idx = .ok input.pos) (word : readArg s val = .ok input.value) (external : view.external) :
    ∃ t, Recognized (plain uses stmt) t ∧ WriteHome e dst (index e pc (.byteStore dst idx val .u8) idx body none)
      val (e.storedWords.admits pc val .u8) yes no t ∧ Edge t input yes no ∧ ∀ host,
        (block t.checks).Safe host input view m ∧ runOp policy s m (.byteStore dst idx val .u8) =
          .ok (stored s m ((block t.checks).store host input view m external)) := by
  let i := index e pc (.byteStore dst idx val .u8) idx body none
  have bounds : BoundsOK input i.bounds .u8 := reach.guard rfl len base position
  have small := reach.size (l := .u8) word
  obtain ⟨t,parse,home⟩ := write (uses := uses) made
  refine ⟨t,parse,home,home.edge,fun host => ?_⟩
  rw [home.program]
  exact ⟨write_safe len backed (addresses_of_read position) bounds small,
    run_store (i := i) len base position word bounds small external⟩

end ViveProofs.Renderer.ByteAccess.Reparse
