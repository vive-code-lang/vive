-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Parsing.Meaning
import ViveProofs.Renderer.ByteAccess.Effects

/-! The inline transfer parser links a worker’s C token stream to
    its positive guard, both continuations and reference effect. -/
namespace ViveProofs.Renderer.ByteAccess.Parsing
open Vive.C
open Scalar (Expr Place Tokens)
open Views.Transfer

open Vive.Core Reference
open Vive.Core.Native.ByteAccess (Index)

private def operand (t : Views.Transfer) (idx : Arg) : Index := ⟨idx,"",mode t.checks.bounds⟩

private theorem read_block (p : Parsed ts t after) (action : t.action = .load out) (idx : Arg) :
    block t.checks = readPlan (operand t idx) (.full .u8) false := by
  unfold block
  rw [p.load action]
  change Block.inlineByte (_ ++ []) = Block.inlineByte _
  rw [List.append_nil]
  rfl

private theorem write_block (t : Views.Transfer) (idx : Arg) :
    block t.checks = writePlan (operand t idx) .u8 (!t.checks.size) := rfl

theorem Parsed.read_allowed (p : Parsed ts t after) (action : t.action = .load out)
    (ok : BoundsOK input (mode t.checks.bounds) .u8) :
    (block t.checks).permits input = true ↔ input.pos < input.length := by
  rw [read_block p action (.lit input.pos)]
  rw [read_permits (show addresses (.lit input.pos) input.pos from rfl) ok]
  change Room input .u8 ↔ _
  rw [←byte_room]
  simp [ByteAccess.Test.eval]

theorem write_allowed (t : Views.Transfer) (ok : BoundsOK input (mode t.checks.bounds) .u8)
    (small : FitsOK input (!t.checks.size) .u8) :
    (block t.checks).permits input = true ↔ input.pos < input.length ∧ input.value ≤ 255 := by
  rw [write_block t (.lit input.pos),write_permits (show addresses (.lit input.pos) input.pos from rfl) ok small]
  rw [←byte_room]
  simp [ByteAccess.Test.eval, show ByteLayout.u8.maxValue = 255 from rfl]

/-- The reference transfer observes exactly the same octet on
    the successful edge of the parsed guard. -/
theorem Parsed.reads (p : Parsed ts t after) (action : t.action = .load out)
    (len : input.length.toNat = v.length) (base : readByteView s src = .ok v)
    (position : readArg s idx = .ok input.pos) (backed : CopyBytes.Backed m v)
    (ok : BoundsOK input (mode t.checks.bounds) .u8) :
    (block t.checks).Safe host input v m ∧
      runOp policy s m (.byteLoad dst src idx .u8) =
        .ok (loaded dst s m ((block t.checks).load host input v m)) := by
  rw [read_block p action idx]
  exact ⟨read_safe len backed (Nat.zero_lt_succ 63) (addresses_of_read position) ok,
    run_load (i := operand t idx) len base position ok⟩

/-- On success the parsed cast and the reference store write the
    same byte. A failed guard preserves the full original memory. -/
theorem writes (t : Views.Transfer) (action : t.action = .store expr)
    (env : Bindings t.toOperands t.checks.bounds lookup input)
    (len : input.length.toNat = v.length) (base : readByteView s dst = .ok v)
    (position : readArg s idx = .ok input.pos) (value : readArg s val = .ok input.value) (backed : CopyBytes.Backed m v)
    (ok : BoundsOK input (mode t.checks.bounds) .u8) (small : FitsOK input (!t.checks.size) .u8) (external : v.external) :
    Eval lookup (.cast (.fixed ⟨false,.u8⟩) expr) (.fixed ⟨false,.u8⟩) input.value.toUInt8.toNat ∧
      (block t.checks).Safe host input v m ∧
      runOp policy s m (.byteStore dst idx val .u8) =
        .ok (stored s m ((block t.checks).store host input v m external)) := by
  rw [write_block t idx]
  exact ⟨(env.value action).narrow,write_safe len backed (addresses_of_read position) ok small,
    run_store (i := operand t idx) len base position value ok small external⟩

end ViveProofs.Renderer.ByteAccess.Parsing
