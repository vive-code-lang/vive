-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Finite.Code

/-! One iteration reads an original field, keeps the greater magnitude
    and stores the bounded rounded value. All byte offsets fit a word. -/
namespace ViveProofs.Libraries.Authored.Numbers.Rows.Finite
open Vive.Core Reference Reference.Library

theorem integer {fn : IntOp} (eq : fn.eval x y = some z)
    (a : readInteger s lhs = .ok x) (b : readInteger s rhs = .ok y) :
    runOp pol s mem (.scalar dst (.integer fn lhs rhs)) =
      .ok ⟨true,s.set! dst (integerValue fn.dst z),mem⟩ := by
  simp only [runOp,scalarResult,a,b,eq,bind,Except.bind,pure,Except.pure]
  rfl

variable {r : Windows} {i : Nat} {prev : Option Nat}
local notation "mem" => image r i
local notation "op" => runOp r.policy
local notation "ss" => state r i prev
local notation "bits" => r.number Format.narrow i

theorem test (h : i ≤ r.count .narrow) :
    op (ss 12) mem (.cmp .lt (.reg 13) (.reg 9)) = .ok ⟨decide (i < r.count .narrow),ss 12,mem⟩ := by
  rw [←cmp_lt (Nat.lt_of_le_of_lt h (r.count_size .narrow)) (r.count_size .narrow)]
  rfl
private theorem fits (h : i < r.count .narrow) : i*4 < 2^64 := by
  change i < r.src.length / 4 at h
  have := r.srcSize
  omega
theorem high (h : i < r.count .narrow) :
    op (ss 14) mem (.bin .mulHi 16 (.reg 13) (.lit 4)) = .ok ⟨true,ss 15,mem⟩ := by
  have eq : IR.Bin.mulHi.eval i.toUInt64 4 = 0 := by
    change (i.toUInt64.toNat * 4 / 2^64).toUInt64 = _
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (r.count_size .narrow)),Nat.div_eq_of_lt (fits h)]
    rfl
  exact binary eq rfl rfl
theorem offset : op (ss 16) mem (.bin .mul 15 (.reg 13) (.lit 4)) = .ok ⟨true,ss 17,mem⟩ := by
  have eq : IR.Bin.mul.eval i.toUInt64 4 = (i*4).toUInt64 := by simp [IR.Bin.eval]
  exact binary eq rfl rfl
theorem fetched (ready : r.ready .narrow) (h : i < r.count .narrow) :
    op (ss 17) mem (.byteLoad 14 1 (.reg 15) .u32le) = .ok ⟨true,ss 18,mem⟩ :=
  r.load (value:=value r) ready h rfl rfl
theorem mask : op (ss 18) mem (.bin .band 18 (.reg 14) (.lit 0x7fffffff)) = .ok ⟨true,ss 19,mem⟩ :=
  binary (fn:=.band) (masked bits) rfl rfl
theorem narrowed : op (ss 19) mem (.scalar 17 (.integer cast (.reg 18) (.lit 0))) = .ok ⟨true,ss 20,mem⟩ :=
  integer (cast_eval (mag_lt r i)) rfl rfl
theorem compared : op (ss 20) mem (.scalar 19 (.integer lt (.reg 8) (.reg 17))) = .ok ⟨true,ss 21,mem⟩ :=
  integer (lt_eval (bounded r i) (mag_lt r i)) rfl rfl
theorem larger : op (ss 22) mem (.cmp .eq (.reg 20) (.lit 1)) =
    .ok ⟨decide (largest r i < mag r i),ss 23,mem⟩ := by
  rw [←test_flag]
  rfl
theorem raised (h : largest r i < mag r i) :
    op (ss 23) mem (.scalar 8 (.integer setMax (.reg 17) (.lit 0))) = .ok ⟨true,ss 24,mem⟩ := by
  change _ = (Except.ok ⟨true,slots r i prev 24 (max (largest r i) (mag r i)),mem⟩ : Result Effect)
  rw [Nat.max_eq_right (Nat.le_of_lt h)]
  exact integer (setMax_eval (mag_lt r i)) rfl rfl
theorem kept (h : ¬ largest r i < mag r i) : ss 23 = ss 24 := by
  change _ = slots r i prev 24 (max (largest r i) (mag r i))
  rw [Nat.max_eq_left (Nat.le_of_not_gt h)]
  rfl

theorem dest (h : i < r.count .narrow) :
    op (ss 29) mem (.bin .shl 26 (.reg 13) (.lit 1)) = .ok ⟨true,ss 30,mem⟩ :=
  binary (scaled false (Nat.lt_trans h (r.count_size .narrow))) rfl rfl
theorem half : op (ss 30) mem (.bin .shr 27 (.reg 23) (.lit 16)) = .ok ⟨true,ss 31,mem⟩ :=
  binary (fn:=.shr) (y:=16) (rounded bits) rfl rfl
theorem wrote (ready : r.ready .narrow) (h : i < r.count .narrow) :
    op (ss 31) mem (.byteStore 0 (.reg 26) (.reg 27) .u16le) = .ok ⟨true,ss 32,image r (i+1)⟩ :=
  r.store (value:=value r) ready h (raw_fits bits) rfl rfl rfl
theorem bump : op (ss 32) (image r (i+1)) (.bin .add 13 (.reg 13) (.lit 1)) =
    .ok ⟨true,state r (i+1) (some i) 12,image r (i+1)⟩ := by
  have eq : IR.Bin.add.eval i.toUInt64 1 = (i+1).toUInt64 := by simp [IR.Bin.eval]
  exact binary eq rfl rfl

end ViveProofs.Libraries.Authored.Numbers.Rows.Finite
