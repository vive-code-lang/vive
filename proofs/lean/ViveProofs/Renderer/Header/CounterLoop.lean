-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Header.CounterValues

/-! Operational proof of the two portable C loops over the parsed
    assignments. A nonzero word loses one zero per iteration. -/
namespace ViveProofs.Renderer.Header.Counters
open Vive (BitEnd)
open Vive.BitCount (scan)
open Vive.C.Scalar Vive.C.Scalar.Header Vive.C.Scalar.Header.Counters
variable {h : Helpers} {env : Bindings} {n v j : Nat} {s : BitEnd} {e : Expr}

private theorem maskHigh : EvalIn h env (endBit .high) (u (2^63)) := rfl
private theorem maskLow : EvalIn h env (endBit .low) (i 1) := rfl

private theorem andWord (a : n < 2^64) (b : v < 2^64) :
    binary .band (u n) (u v) = some (u (n &&& v)) := by
  change some (converted .u64 (CType.u64.pattern (CType.u64.convert n) &&&
    CType.u64.pattern (CType.u64.convert v) : Nat)) = _
  rw [conv a,conv b,pat a,pat b,uc (Nat.and_lt_two_pow n b)]

private theorem tested (read : EvalIn h env word (u n)) (limit : n < 2^64) :
    EvalIn h env (test s) (truth (CountScan.test s n)) := by
  cases s with
  | high =>
    have masked : EvalIn h env (.binary .band word (endBit .high)) (u (n &&& 2^63)) := by
      unfold EvalIn
      rw [Expr.eval,read,maskHigh]
      exact andWord limit (by decide)
    have eq : ((n &&& 2^63) == 0) = CountScan.test .high n := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,CountScan.test,decide_eq_true_eq]
      exact CountScan.top limit
    rw [←eq]
    exact notVal masked
  | low =>
    have masked : EvalIn h env (.binary .band word (endBit .low)) (u (n%2)) := by
      unfold EvalIn
      rw [Expr.eval,read,maskLow]
      change binary .band (u n) (u 1) = _
      rw [andWord limit (by decide)]
      simp
    exact notVal masked

private theorem shifted (read : EvalIn h env word (u n)) (bound : CountScan.next s n < 2^64) :
    EvalIn h env (.binary (if s = .high then .shl else .shr) word (int 1)) (u (CountScan.next s n)) := by
  unfold EvalIn
  rw [Expr.eval,read,integer 1 (by decide)]
  cases s with
  | high =>
    change some (converted .u64 ((n : Int)*2)) = some (u (2*n))
    have eq : (n : Int)*2 = (2*n : Nat) := by omega
    rw [eq,uc (n := 2*n) bound]
  | low =>
    change some (Number.mk .u64 ((n : Int) >>> 1)) = some (u (n/2))
    simp [Int.natCast_shiftRight,Nat.shiftRight_eq_div_pow,u,num]

private theorem increment (read : EvalIn h env count (u j)) (bound : j+1 < 2^64) :
    EvalIn h env (.binary .add count (int 1)) (u (j+1)) := by
  unfold EvalIn
  rw [Expr.eval,read,integer 1 (by decide)]
  change some (converted .u64 (CType.u64.convert j + 1)) = _
  rw [conv (by omega),show (j : Int)+1 = ↑(j+1 : Nat) from rfl,uc bound]

private def pair (n j : Nat) (tail : Bindings) : Bindings :=
  ("count",u j) :: ("word",u n) :: tail

private theorem update_one (cell : env.lookup name = some (u old)) (fit : v < 2^64) (rhs : EvalIn h env e (u v)) :
    mutate h env ((name,e) :: rest) = mutate h ((name,u v) :: env) rest := by
  rw [mutate,cell,rhs]
  change mutate h ((name,converted .u64 v) :: env) rest = _
  rw [uc fit]

private theorem moves (amount : CountScan.next s n < 2^64) (room : j+1 < 2^64) :
    mutate h (pair n j tail) (updates s) = some (pair (CountScan.next s n) (j+1) (pair n j tail)) := by
  have val : (pair n j tail).lookup "word" = some (u n) := rfl
  have counter : (("word",u (CountScan.next s n)) :: pair n j tail).lookup "count" = some (u j) := rfl
  rw [updates,update_one val amount (shifted (loaded val) amount),update_one counter room (increment (loaded counter) room)]
  rfl

private theorem step (test_ : EvalIn h env e (truth flag)) :
    iterate h e ops (k+1) env = if flag then (mutate h env ops).bind (iterate h e ops k) else some env := by
  rw [iterate,test_]
  cases flag <;> rfl

/-- The accumulator plus the remaining count is invariant. The
    remaining count strictly decreases when the condition is true. -/
private theorem finishes (nonzero : n ≠ 0) (bound : n < 2^64) (total : j + scan s 64 n < 2^64)
    (budget : scan s 64 n < fuel) :
    ∃ last more, iterate h (test s) (updates s) fuel (pair n j tail) =
      some (pair last (j + scan s 64 n) more) := by
  induction fuel generalizing n j tail with
  | zero => omega
  | succ k ih =>
    have read : EvalIn h (pair n j tail) word (u n) := loaded rfl
    rw [step (tested read bound)]
    cases test_ : CountScan.test s n
    · rw [CountScan.stop test_]
      exact ⟨n,tail,rfl⟩
    · obtain ⟨pos,fit,eq⟩ := CountScan.step nonzero bound test_
      rw [moves fit (by omega),eq,←Nat.add_assoc]
      exact ih pos fit (by omega) (by omega)

theorem portable_ok (nonzero : n ≠ 0) (bound : n < 2^64) (budget : scan s 64 n < fuel) :
    (portable s).eval h [("word",u n)] fuel = some (u (scan s 64 n)) := by
  have max := CountScan.positive (side := s) nonzero bound
  obtain ⟨last,more,run⟩ := finishes (h := h) (tail := []) (j := 0) nonzero bound (by omega) budget
  simp only [Nat.zero_add] at run
  change (Body.loop (test s) (updates s) (.done count)).eval h (pair n 0 []) fuel = _
  rw [Body.eval,run]
  change (Body.done count).eval h (pair last (scan s 64 n) more) fuel = _
  exact done (t := .u64) rfl (by omega)

end ViveProofs.Renderer.Header.Counters
