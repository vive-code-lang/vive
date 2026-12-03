-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Selection
import ViveProofs.Renderer.Words.Algebra

/-! Expressions of the word helpers, including promotions out of a
    narrow unsigned lane and target constant-detection hints. -/
namespace ViveProofs.Renderer.Header
open Vive.Core
open Vive.C.Scalar Vive.C.Scalar.Header Selection
open Renderer.Words (number)
open Renderer.Workers (word_cast)

abbrev EvalIn (h : Helpers) (env : Bindings) (e : Expr) (n : Number) :=
  e.eval (environment env) h = some n

abbrev Pushes (h : Helpers) (env : Bindings) (e : Expr) (n : UInt64) := EvalIn h env e (number n)
abbrev pair (a b : UInt64) : Bindings := [("x",number a),("y",number b)]
abbrev amount (a : UInt64) : Int := a.toNat
def bound (a : UInt64) := min (amount a) 65535

variable {h : Helpers} {env : Bindings} {e f : Expr} {a b : UInt64}

theorem readX : Pushes h (pair a b) x a := rfl
theorem readY : Pushes h (pair a b) y b := rfl

theorem limit_eval : EvalIn h env limit ⟨.int,65535⟩ := rfl

theorem test_eval (hx : Pushes h env e a) (hy : Pushes h env f b) :
    EvalIn h env (.binary .lt e f) (truth (amount a < amount b)) := by
  unfold EvalIn
  rw [Expr.eval,hx,hy]
  change some (truth (CType.u64.convert a.toNat < CType.u64.convert b.toNat)) = _
  rw [word_cast,word_cast]

theorem bitwise (hx : Pushes h env e a) (hy : Pushes h env f b) :
    Pushes h env (.binary .bor e f) (a ||| b) := by
  unfold Pushes EvalIn
  rw [Expr.eval,hx,hy]
  exact Words.bor a b

private theorem under (hx : Pushes h env e a) :
    EvalIn h env (.binary .lt e limit) (truth (amount a < 65535)) := by
  unfold EvalIn
  rw [Expr.eval,hx,limit_eval]
  change some (truth (CType.u64.convert a.toNat < (65535 : Int))) = _
  rw [word_cast]

private theorem within (hx : Pushes h env e a) :
    EvalIn h env (.binary .le e limit) (truth (amount a ≤ 65535)) := by
  unfold EvalIn
  rw [Expr.eval,hx,limit_eval]
  change some (truth (CType.u64.convert a.toNat ≤ (65535 : Int))) = _
  rw [word_cast]

def eligible (h : Helpers) (e : Expr) (a : UInt64) : Bool :=
  h.known (.binary .le e limit) && amount a ≤ 65535

theorem eligible_bound (hlt : eligible h e a) : amount a ≤ 65535 := by
  simp [eligible] at hlt
  exact hlt.2

theorem guard_eval (hx : Pushes h env e a) : EvalIn h env (guardLane e) (truth (eligible h e a)) := by
  have hint : EvalIn h env (.compileTime (.binary .le e limit)) (truth (h.known (.binary .le e limit))) := rfl
  unfold EvalIn guardLane
  rw [Expr.eval,hint,within hx]
  cases hflag : h.known (.binary .le e limit) <;> by_cases ha : amount a ≤ 65535 <;>
    simp [hflag,ha,truth,eligible]

theorem lane_ok {n : Int} (lower : 0 ≤ n) (upper : n ≤ 65535) : u16.Fits n := ⟨lower,upper⟩

theorem bound_fit (a : UInt64) : u16.Fits (bound a) := by
  apply lane_ok <;> unfold bound amount <;> omega

theorem lane_eval (hx : Pushes h env e a) (fit : amount a ≤ 65535) :
    EvalIn h env (lane e) ⟨u16,amount a⟩ := by
  unfold EvalIn lane
  rw [Expr.eval,hx]
  simp [converted,number,convert_id (lane_ok (by unfold amount; omega) fit)]

theorem clip_eval (hx : Pushes h env e a) :
    EvalIn h env (clip e) ⟨.int,bound a⟩ := by
  have ty : (lane e).type (environment env) = some u16 := rfl
  have lim : limit.type (environment env) = some .int := rfl
  unfold EvalIn clip
  rw [Expr.eval,ty,lim,under hx,limit_eval]
  by_cases ha : amount a < 65535
  · have small : amount a ≤ 65535 := by omega
    have it : CType.int.Fits (amount a) := by change -(2^31) ≤ (a.toNat : Int) ∧ (a.toNat : Int) ≤ 2^31-1; unfold amount at ha; omega
    rw [lane_eval hx small]
    simp [ha,truth,show u16.common .int = .int from rfl,converted,convert_id it,bound,Int.min_eq_left small]
  · have big : 65535 ≤ amount a := by omega
    simp [ha,truth,bound,Int.min_eq_right big]
    rfl

theorem elements (high : Bool) (lhs : EvalIn h env e ⟨u16,l⟩) (rhs : EvalIn h env f ⟨u16,r⟩) :
    EvalIn h env (.elementwise high e f) ⟨u16,if high then max l r else min l r⟩ := by
  unfold EvalIn
  rw [Expr.eval,lhs,rhs]
  simp [elementwise]

end ViveProofs.Renderer.Header
