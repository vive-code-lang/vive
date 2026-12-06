-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Header.Expressions
import ViveProofs.Renderer.Plain.Residues

/-! The fallback and clipped implementations compute the same extrema.
    The lane conditions suffice for every compiler hint. -/
namespace ViveProofs.Renderer.Header
open Vive.Core
open Vive.C.Scalar Vive.C.Scalar.Header Selection
open Renderer.Words (number)
open Renderer.Workers (word_cast)
variable {h : Helpers} {env : Bindings} {e : Expr} {a b : UInt64} {ty src : CType}
variable {id : String} {v : Int} {next yes no : Body} {flag : Bool}

private theorem twice (ty : CType) (v : Int) : ty.convert (ty.convert v) = ty.convert v :=
  convert_id (convert_range _ v)

private theorem choose_body (annotated active : Bool) (yes no : Int) (same : ty.common ty = ty) :
    (choose annotated).body.eval h
      [("test",truth active),("yes",converted ty yes),("no",converted ty no)] (result := ty) =
      some (converted ty (if active then yes else no)) := by
  cases annotated <;> cases active <;>
    change some (converted ty ((ty.common ty).convert (ty.convert _))) = _ <;>
    simp [same,converted,twice]

theorem choose_ok (annotated : Bool) (c yes no : Number) :
    (choose annotated).apply h [c,yes,no] = some (selectWord c yes no) := by
  change (choose annotated).body.eval h
    [("test",truth (c.val != 0)),("yes",converted .u64 yes.val),("no",converted .u64 no.val)] = _
  rw [choose_body _ _ _ _ (ty := .u64) rfl]
  simp [selectWord]

theorem choose32_ok (annotated : Bool) (c yes no : Number) :
    (choose32 annotated).apply h [c,yes,no] = some (converted .u32 (selectWord c yes no).val) := by
  change (choose annotated).body.eval h
    [("test",truth (c.val != 0)),("yes",converted .u32 yes.val),("no",converted .u32 no.val)]
    (result := .u32) = _
  rw [choose_body _ _ _ _ (ty := .u32) rfl]
  have low (v : Int) : CType.u32.convert (CType.u64.convert v) = CType.u32.convert v :=
    Plain.via_word _ v
  simp [selectWord,converted,low]

abbrev Chooses (h : Helpers) := ∀ c yes no, h.select c yes no = some (selectWord c yes no)

def answer (high : Bool) (a b : UInt64) : Int :=
  if high then max (amount a) (amount b) else min (amount a) (amount b)

private theorem fit (hi : Bool) (a b : UInt64) : CType.u64.Fits (answer hi a b) := by
  have ha := word_range a
  have hb := word_range b
  change 0 ≤ answer hi a b ∧ answer hi a b ≤ CType.u64.upper
  cases hi <;> simp [answer,amount] <;> omega

private theorem done (read : EvalIn h env e ⟨ty,v⟩) (fits_ : CType.u64.Fits v) :
    (Body.done e).eval h env = some ⟨.u64,v⟩ := by
  rw [Body.eval,read]
  simp [converted,convert_id fits_]

private theorem local_eval (read : EvalIn h env e ⟨src,v⟩) (fits_ : ty.Fits v) :
    (Body.bind id ty e next).eval h env = next.eval h ((id,⟨ty,v⟩)::env) := by
  rw [Body.eval,read]
  simp [converted,convert_id fits_]

private theorem branch (read : EvalIn h env e (truth flag)) :
    (Body.branch e yes no).eval h env = if flag then yes.eval h env else no.eval h env := by
  rw [Body.eval,read]
  cases flag <;> rfl

private theorem invocation {test lhs rhs : Expr} (calls : Chooses h) (test_ : EvalIn h env test (truth flag))
    (left : Pushes h env lhs a) (right : Pushes h env rhs b) :
    EvalIn h env (.wordSelect test lhs rhs) ⟨.u64,if flag then amount a else amount b⟩ := by
  unfold EvalIn
  rw [Expr.eval,test_,left,right]
  cases flag <;> simp [calls,truth,selectWord,converted,number,word_cast]

theorem fallback_ok (calls : Chooses h) (high : Bool) (a b : UInt64) :
    (fallback high).eval h (pair a b) = some ⟨.u64,answer high a b⟩ := by
  have test_ := test_eval (readX (h := h) (a := a) (b := b)) readY
  have left := invocation calls test_ readX readY
  have right := invocation calls test_ readY readX
  have lo : (if decide (amount a < amount b) then amount a else amount b) = answer false a b := by
    simp [answer,amount]; split <;> omega
  have hi : (if decide (amount a < amount b) then amount b else amount a) = answer true a b := by
    simp [answer,amount]; split <;> omega
  rw [lo] at left
  rw [hi] at right
  cases high with
  | false => exact done left (fit false a b)
  | true => exact done right (fit true a b)

private theorem clipped_right (ha : amount a ≤ 65535) :
    clipRight.eval h (pair a b) = some ⟨.u64,answer false a b⟩ := by
  rw [clipRight,local_eval (clip_eval readY) (bound_fit b)]
  let values := ("right",Number.mk u16 (bound b)) :: pair a b
  have first : Pushes h values x a := rfl
  have second : EvalIn h values (load "right") ⟨u16,bound b⟩ := rfl
  have v := elements false (lane_eval first ha) second
  have eq : min (amount a) (bound b) = answer false a b := by simp [answer,bound]; omega
  simp [eq] at v
  exact done v (fit false a b)

private theorem clipped_left (hb : amount b ≤ 65535) :
    clipLeft.eval h (pair a b) = some ⟨.u64,answer false a b⟩ := by
  rw [clipLeft,local_eval (clip_eval readX) (bound_fit a)]
  let values := ("left",Number.mk u16 (bound a)) :: pair a b
  have first : EvalIn h values (load "left") ⟨u16,bound a⟩ := rfl
  have second : Pushes h values y b := rfl
  have v := elements false first (lane_eval second hb)
  have eq : min (bound a) (amount b) = answer false a b := by simp [answer,bound]; omega
  simp [eq] at v
  exact done v (fit false a b)

theorem min_ok (calls : Chooses h) : minBody.eval h (pair a b) = some ⟨.u64,answer false a b⟩ := by
  rw [minBody,branch (guard_eval readX)]
  split
  · exact clipped_right (eligible_bound ‹_›)
  rw [branch (guard_eval readY)]
  split
  · exact clipped_left (eligible_bound ‹_›)
  exact fallback_ok calls ..

private theorem fits_both (bound : amount (a ||| b) ≤ 65535) : amount a ≤ 65535 ∧ amount b ≤ 65535 := by
  unfold amount at bound ⊢
  rw [UInt64.toNat_or] at bound
  have first : a.toNat ≤ a.toNat ||| b.toNat := Nat.left_le_or
  have second : b.toNat ≤ a.toNat ||| b.toNat := Nat.right_le_or
  omega

theorem max_ok (calls : Chooses h) : maxBody.eval h (pair a b) = some ⟨.u64,answer true a b⟩ := by
  rw [maxBody,branch (guard_eval (bitwise readX readY))]
  split
  · obtain ⟨ha,hb⟩ := fits_both (eligible_bound ‹_›)
    exact done (elements true (lane_eval readX ha) (lane_eval readY hb)) (fit true a b)
  exact fallback_ok calls ..

theorem extrema_ok (calls : Chooses h) (high fast : Bool) (a b : Number) :
    (extrema high fast).apply h [a,b] = some (extremeWord high a b) := by
  change (extrema high fast).body.eval h [("x",converted .u64 a.val),("y",converted .u64 b.val)] = _
  simp only [converted,extremeWord,u64_convert]
  change (extrema high fast).body.eval h (pair (intWord a.val) (intWord b.val)) =
    some ⟨.u64,answer high (intWord a.val) (intWord b.val)⟩
  cases fast with
  | false => exact fallback_ok calls ..
  | true =>
    cases high with
    | false => exact min_ok calls
    | true => exact max_ok calls

end ViveProofs.Renderer.Header
