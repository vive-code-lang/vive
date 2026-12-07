-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Counters
import ViveProofs.Renderer.Header.CountScan
import ViveProofs.Renderer.Header.Expressions

/-! The guarded intrinsic paths of the runtime header. The parameter
    conversion determines the word seen by the intrinsic. -/
namespace ViveProofs.Renderer.Header.Counters
open Vive (BitEnd)
open Vive.BitCount (scan leading trailing)
open Vive.C.Scalar Vive.C.Scalar.Header Vive.C.Scalar.Header.Counters
variable {h : Helpers} {env : Bindings} {n : Nat} {e : Expr} {s : BitEnd} {f : Counter}

def num (t : CType) (n : Nat) : Number := ⟨t,n⟩
abbrev u (n : Nat) := num .u64 n
abbrev i (n : Nat) := num .int n

theorem uFit (hn : n < 2^64) : CType.u64.Fits n :=
  unsigned_fits .u64 rfl hn

theorem conv (hn : n < 2^64) : CType.u64.convert n = n := convert_id (uFit hn)

theorem uc (hn : n < 2^64) : converted .u64 n = u n := by simp [converted,conv hn,u,num]

theorem pat (hn : n < 2^64) : CType.u64.pattern n = n :=
  pattern_of_lt .u64 hn

theorem inWord (x : Int) : converted .u64 x = u (CType.u64.pattern x) := by
  simp [converted,u,num,u64_convert,u64_pattern]

theorem inShort (x : Int) : converted .u32 x = num .u32 (CType.u32.pattern x) := by
  change Number.mk .u32 (x % 2^32) = Number.mk .u32 (x % 2^32).toNat
  congr 1
  omega

theorem p32 (hn : n < 2^32) : CType.u32.pattern n = n := by
  change ((n : Int) % 2^32).toNat = _
  omega

theorem bound (x : Int) : CType.u64.pattern x < 2^64 := by
  change (x % 2^64).toNat < _
  omega

theorem bound32 (x : Int) : CType.u32.pattern x < 2^32 := by
  change (x % 2^32).toNat < _
  omega

theorem loaded {t : Number} (read : env.lookup name = some t) : EvalIn h env (Selection.load name) t := by
  simp [EvalIn,Selection.load,Expr.eval,environment,read]

theorem integer (n : Nat) (small : n < 2^31) : EvalIn h env (int n) (i n) := by
  have fit : 0 ≤ (n : Int) ∧ (n : Int) ≤ CType.int.upper := by
    change 0 ≤ (n : Int) ∧ (n : Int) ≤ 2147483647
    omega
  exact if_pos fit

theorem done (rhs : EvalIn h env e (num t n)) (range : n < 2^64) :
    (Body.done e).eval h env k = some (u n) := by
  rw [Body.eval,rhs]
  simp [num,uc range]

theorem branch (test : EvalIn h env e (truth flag)) :
    (Body.branch e first second).eval h env k =
      if flag then first.eval h env k else second.eval h env k := by
  rw [Body.eval,test]
  cases flag <;> rfl

theorem notVal (x : EvalIn h env e (num t n)) :
    EvalIn h env (.unary .logicalNot e) (truth (n == 0)) := by
  unfold EvalIn
  rw [Expr.eval,x]
  simp [unary,num]
  apply congrArg truth
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

private theorem builtin (x : EvalIn h env e (u n)) (pos : n ≠ 0) (limit : n < 2^64) :
    EvalIn h env (.builtinCount (.full s) e) (i (scan s 64 n)) := by
  unfold EvalIn
  rw [Expr.eval,x]
  simp [Counter.intrinsic,Counter.parameter,Counter.side,pat limit,pos,i,u,num]
  rfl

private theorem overhead : EvalIn h env padding (u 0) := rfl

private theorem subtract (val : n < 2^64) : binary .sub (i n) (u 0) = some (u n) := by
  change some (converted .u64 (CType.u64.convert n - 0)) = _
  simp [conv val,uc val]

theorem native_ok (val : EvalIn h env word (u n)) (pos : n ≠ 0) (limit : n < 2^64) :
    (native s).eval h env k = some (u (scan s 64 n)) := by
  have count := CountScan.positive (side := s) pos limit
  have intrinsic := builtin (s := s) val pos limit
  cases s with
  | low => exact done intrinsic (by omega)
  | high =>
    apply done (t := .u64) _ (by omega)
    change (Expr.binary .sub (.builtinCount (.full .high) word) padding).eval _ _ = _
    rw [Expr.eval,intrinsic,overhead]
    exact subtract (by omega)

private theorem int32 (small : n ≤ 64) : CType.int.Fits n := by
  change -2147483648 ≤ (n : Int) ∧ (n : Int) ≤ 2147483647
  omega

private theorem test32 (val : EvalIn h env word (num .u32 n)) (hn : n < 2^32) :
    EvalIn h env (.cond word (.builtinCount (.from32 .high) word) (int 32)) (i (leading 32 n)) := by
  have fit := Vive.BitCount.scan_le .high hn
  change leading 32 n ≤ 32 at fit
  have good : CType.int.convert (leading 32 n) = leading 32 n := convert_id (int32 (by omega))
  unfold EvalIn
  rw [Expr.eval]
  by_cases pos : n = 0
  · subst n
    simp [val,Expr.type,int,Expr.eval,converted,num,i]
    rfl
  · have intrinsic : EvalIn h env (.builtinCount (.from32 .high) word) (i (leading 32 n)) := by
      unfold EvalIn
      rw [Expr.eval,val]
      simp [Counter.intrinsic,Counter.parameter,Counter.side,p32 hn,pos,i,num,Vive.BitCount.scan]
      rfl
    simp [val,Expr.type,int,converted,num,i,intrinsic,show (n : Int) ≠ 0 by omega,good,show CType.int.common .int = .int from rfl]

private theorem plus32 (hn : n ≤ 32) : binary .add (i 32) (i n) = some (i (32+n)) := by
  change arithmetic .int (32 + CType.int.convert n) = _
  rw [convert_id (int32 (by omega)),show (32 : Int) + n = ↑(32+n : Nat) from rfl]
  have fit : CType.int.Fits (32+n : Nat) := int32 (by omega)
  unfold arithmetic
  rw [if_neg (fun bad => bad.2 fit)]
  simp only [converted,convert_id fit,i,num]

theorem short_ok (val : EvalIn h env word (num .u32 n)) (hn : n < 2^32) :
    (Body.done fast32).eval h env k = some (u (leading 64 n)) := by
  have fit : leading 32 n ≤ 32 := Vive.BitCount.scan_le .high hn
  rw [← CountScan.leading32 hn]
  refine done (t := .int) ?_ (by omega)
  unfold EvalIn fast32
  rw [Expr.eval,integer 32 (by decide),test32 val hn]
  exact plus32 fit

private theorem negate32 (pos : n ≠ 0) (hn : n < 2^32) :
    unary .negate (num .u32 n) = some (num .u32 (2^32-n)) := by
  change some (Number.mk .u32 (-↑n % 2^32)) = _
  have eq : (-↑n : Int) % 2^32 = ↑(2^32-n : Nat) := by omega
  rw [eq]
  rfl

private theorem isolate32 (pos : n ≠ 0) (hn : n < 2^32) :
    binary .band (num .u32 n) (num .u32 (2^32-n)) = some (num .u32 (2 ^ trailing 32 n)) := by
  have cv : ∀ a : Nat, a < 2^32 → CType.u32.convert a = a := fun _ h =>
    convert_id (unsigned_fits .u32 rfl h)
  have neg : 2^32-n < 2^32 := by omega
  have small := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) (Vive.BitCount.trailing_pos pos hn)
  change some (converted .u32 (CType.u32.pattern (CType.u32.convert n) &&&
    CType.u32.pattern (CType.u32.convert (↑(2^32-n : Nat))) : Nat)) = _
  rw [cv n hn,cv _ neg,p32 hn,p32 neg,Vive.BitCount.isolate pos hn,inShort,p32 small]

private theorem isolate_ok (val : EvalIn h env word (num .u32 n)) (pos : n ≠ 0) (hn : n < 2^32) :
    EvalIn h env isolated (num .u32 (2 ^ trailing 32 n)) := by
  unfold EvalIn isolated
  rw [Expr.eval,val,Expr.eval,val]
  change (unary .negate (num .u32 n)).bind (binary .band (num .u32 n)) = _
  rw [negate32 pos hn]
  exact isolate32 pos hn

private theorem minus31 {m : Nat} (eq : n + m = 31) :
    binary .sub (i 31) (i n) = some (i m) := by
  change arithmetic .int (31 - CType.int.convert n) = _
  rw [convert_id (int32 (by omega)),show (31 : Int) - n = m by omega]
  have fit := int32 (n := m) (by omega)
  unfold arithmetic
  rw [if_neg (fun bad => bad.2 fit)]
  simp only [converted,convert_id fit,i,num]

theorem low32_ok (val : EvalIn h env word (num .u32 n)) (hn : n < 2^32) :
    low32.eval h env k = some (u (trailing 64 n)) := by
  unfold low32
  rw [branch (notVal val)]
  by_cases pos : n = 0
  · subst n
    rw [if_pos (by rfl),Vive.BitCount.trailing_zero]
    exact done (integer 64 (by decide)) (by decide)
  rw [if_neg (by simpa using pos),CountScan.trailing_extend 32 pos hn]
  have t := Vive.BitCount.trailing_pos pos hn
  have small := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) t
  have nz : 2 ^ trailing 32 n ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have bound := Vive.BitCount.leading_pos nz small
  rw [Nat.log2_two_pow] at bound
  have bit := isolate_ok val pos hn
  have high : EvalIn h env (.builtinCount (.from32 .high) isolated) (i (leading 32 (2 ^ trailing 32 n))) := by
    unfold EvalIn
    rw [Expr.eval,bit]
    simp [Counter.intrinsic,Counter.parameter,Counter.side,p32 small,nz,i,num,scan]
    rfl
  refine done (t := .int) ?_ (by omega)
  unfold EvalIn
  rw [Expr.eval,integer 31 (by decide),high]
  exact minus31 (by omega)

end ViveProofs.Renderer.Header.Counters
