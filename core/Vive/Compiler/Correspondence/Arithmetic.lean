-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Trace

namespace Vive.Compiler.Correspondence
open Core Reference

inductive Arithmetic where
  | add | sub | mul
  deriving DecidableEq

namespace Arithmetic

def op : Arithmetic → IR.Bin
  | .add => .add | .sub => .sub | .mul => .mul

def fits (k : Arithmetic) (a b : UInt64) : Bool :=
  match k with
  | .add => a.toNat + b.toNat < 2^64
  | .sub => b.toNat ≤ a.toNat
  | .mul => a.toNat * b.toNat < 2^64

def exactValue (k : Arithmetic) (a b : UInt64) : Nat :=
  match k with
  | .add => a.toNat + b.toNat
  | .sub => a.toNat - b.toNat
  | .mul => a.toNat * b.toNat

def modular (k : Arithmetic) (a b : UInt64) : Nat :=
  match k with
  | .sub => (2^64 + a.toNat - b.toNat) % 2^64
  | _ => exactValue k a b % 2^64

theorem wraps (k : Arithmetic) (a b : UInt64) : (k.op.eval a b).toNat = k.modular a b := by
  cases k <;> simp [modular,exactValue,op,IR.Bin.eval,UInt64.toNat_add,UInt64.toNat_mul,UInt64.toNat_sub]
  have := b.toNat_lt
  omega

theorem exact_result (pass : fits k a b = true) : (k.op.eval a b).toNat = k.exactValue a b := by
  cases k <;> simp [fits,op,IR.Bin.eval,exactValue] at pass ⊢
  · exact Nat.mod_eq_of_lt pass
  · exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr pass)
  · exact Nat.mod_eq_of_lt pass

private theorem high_zero (a b : UInt64) :
    IR.Bin.mulHi.eval a b = 0 ↔ a.toNat * b.toNat < 2^64 := by
  have bound : a.toNat*b.toNat < 2^64 * 2^64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt b.toNat_lt))
      (Nat.mul_lt_mul_of_pos_right a.toNat_lt (by decide))
  have upper : a.toNat*b.toNat / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr bound
  simp [IR.Bin.eval,←UInt64.toNat_inj,Nat.mod_eq_of_lt upper]
  omega

def passes (k : Arithmetic) (a b : UInt64) : Bool :=
  match k with
  | .add => IR.Cmp.le.eval a (IR.Bin.add.eval a b)
  | .sub => IR.Cmp.le.eval b a
  | .mul => IR.Cmp.eq.eval (IR.Bin.mulHi.eval a b) 0

theorem guard_exact (k : Arithmetic) (a b : UInt64) : passes k a b = fits k a b := by
  apply Bool.eq_iff_iff.mpr
  cases k <;> simp [passes,IR.Cmp.eval,fits,high_zero,UInt64.le_iff_toNat_le]
  simp only [IR.Bin.eval,UInt64.toNat_add]
  have := a.toNat_lt
  have := b.toNat_lt
  omega

/-- An ordered action sequence for one authored operator. The position
    returned refers to the low word, even when overflow checks follow it. -/
def stages (k : Arithmetic) (wrapping : Bool) (a b : Symbol) (t : Nat) : Meaning :=
  if wrapping then ⟨[.binary k.op a b], .value t 0⟩
  else match k with
  | .add => ⟨[.binary .add a b, .test .le a (.value t 0)], .value t 0⟩
  | .sub => ⟨[.test .le b a, .binary .sub a b], .value (t+1) 0⟩
  | .mul => ⟨[.binary .mul a b, .binary .mulHi a b, .test .eq (.value (t+1) 0) (.word 0)], .value t 0⟩

abbrev Holds (e : Env) (s : Symbol) (x : UInt64) := s.get e = some (some (.word x))

theorem Holds.push (h : Holds e s x) (row : Slots) : Holds (e.push row) s x := by
  cases s with
  | vacant | word => exact h
  | value i j =>
    have inside : i < e.size := by
      simp [Holds, Symbol.get] at h
      obtain ⟨_,found,_⟩ := h
      exact (Array.getElem?_eq_some_iff.mp found).1
    simpa [Holds,Symbol.get,Array.getElem?_push_lt inside,getElem?_pos e i inside] using h

/-- Each successful action contributes one row. A later subexpression can
    still read every word produced before these actions. -/
structure Extension (e next : Env) (count : Nat) : Prop where
  size : next.size = e.size + count
  holds : ∀ {s x}, Holds e s x → Holds next s x

theorem Extension.refl (e : Env) : Extension e e 0 :=
  ⟨rfl, fun h => h⟩

theorem Extension.push (h : Extension e next count) (row : Slots) :
    Extension e (next.push row) (count+1) :=
  ⟨by simp [h.size,Nat.add_assoc], fun x => (h.holds x).push row⟩

theorem fresh (e : Env) (w : UInt64) : Holds (e.push #[some (.word w)]) (.value e.size 0) w := by
  simp [Holds,Symbol.get]

theorem binary {op : IR.Bin} (l : Holds e a u) (r : Holds e b v)
    (h : Evaluation p policy answer (.binary op a b::rest) e m ok out final) :
    Evaluation p policy answer rest (e.push #[some (.word (op.eval u v))]) m ok out final := by
  cases h with
  | refused head => cases head
  | next head next =>
    cases head
    simp_all [Holds]

theorem test (l : Holds e a u) (r : Holds e b v)
    (h : Evaluation p policy answer (.test cmp a b::rest) e m ok out final) :
    if cmp.eval u v then Evaluation p policy answer rest (e.push #[]) m ok out final
    else ok = false ∧ out = none ∧ final = m := by
  have atTest {pass row post} (s : Performed p policy e m (.test cmp a b) pass row post) :
      pass = cmp.eval u v ∧ row = #[] ∧ post = m := by cases s; simp_all [Holds]
  cases h with
  | refused head => obtain ⟨checked,_,rfl⟩ := atTest head; simp [←checked]
  | next head next => obtain ⟨checked,rfl,rfl⟩ := atTest head; simpa [←checked] using next

/-- Interpret an operator in any larger source expression. Success resumes
    with the exact or modular answer. Overflow refuses before the suffix. -/
theorem stages_prefix (l : Holds e a x) (r : Holds e b y)
    (h : Evaluation p policy answer ((stages k wrap a b e.size).actions ++ rest) e m ok out final) :
    if wrap || fits k x y then
      ∃ e' w, Extension e e' (stages k wrap a b e.size).actions.length ∧
        Holds e' (stages k wrap a b e.size).result w ∧
        w.toNat = (if wrap then modular k x y else exactValue k x y) ∧
        Evaluation p policy answer rest e' m ok out final
    else ok = false ∧ out = none ∧ final = m := by
  cases wrap with
  | true =>
    simp only [Bool.true_or, ↓reduceIte, stages] at h ⊢
    exact ⟨_,_,(Extension.refl e).push _,fresh e _,wraps k x y,binary l r h⟩
  | false =>
    simp only [Bool.false_or,Bool.false_eq_true,↓reduceIte] at h ⊢
    cases k with
    | add =>
      have step := test (l.push _) (fresh e _) (binary l r h)
      change ite (passes .add x y) _ _ at step
      rw [guard_exact] at step
      split <;> simp_all only [Bool.false_eq_true,↓reduceIte,and_self]
      exact ⟨_,_,((Extension.refl e).push _).push _,(fresh e _).push _,exact_result (k := .add) (by assumption),step⟩
    | sub =>
      have step := test r l h
      change ite (passes .sub x y) _ _ at step
      rw [guard_exact] at step
      split <;> simp_all only [Bool.false_eq_true,↓reduceIte,and_self]
      have next := binary (l.push _) (r.push _) step
      refine ⟨_,_,((Extension.refl e).push _).push _,?_,exact_result (k := .sub) (by assumption),next⟩
      simpa [stages] using fresh (e.push #[]) (op .sub |>.eval x y)
    | mul =>
      have high := binary (l.push _) (r.push _) (binary l r h)
      let low := e.push #[some (.word (IR.Bin.mul.eval x y))]
      have hi : Holds (low.push #[some (.word (IR.Bin.mulHi.eval x y))]) (.value (e.size+1) 0)
          (IR.Bin.mulHi.eval x y) := by simpa [low] using fresh low (IR.Bin.mulHi.eval x y)
      have step := test hi (v := 0) (by rfl) high
      change ite (passes .mul x y) _ _ at step
      rw [guard_exact] at step
      split <;> simp_all only [Bool.false_eq_true,↓reduceIte,and_self]
      exact ⟨_,_,(((Extension.refl e).push _).push _).push _,((fresh e _).push _).push _,
        exact_result (k := .mul) (by assumption),step⟩

theorem stages_sound (l : Holds e a x) (r : Holds e b y)
    (h : Evaluation p policy answer ((stages k wrap a b e.size).actions ++ rest) e m ok out final) :
    if wrap || fits k x y then
      ∃ e' w, Holds e' (stages k wrap a b e.size).result w ∧
        w.toNat = (if wrap then modular k x y else exactValue k x y) ∧
        Evaluation p policy answer rest e' m ok out final
    else ok = false ∧ out = none ∧ final = m := by
  have result := stages_prefix l r h
  split <;> simp only [*,↓reduceIte] at result
  · obtain ⟨e',w,_,rest⟩ := result
    exact ⟨e',w,rest⟩
  · exact result

/-- Framed code checks the high product before writing a retained destination. -/
def frameProduct (a b : Symbol) (t : Nat) : Meaning :=
  ⟨[.binary .mulHi a b, .test .eq (.value t 0) (.word 0), .binary .mul a b], .value (t+2) 0⟩

theorem frameProduct_prefix (l : Holds e a x) (r : Holds e b y)
    (h : Evaluation p policy answer ((frameProduct a b e.size).actions ++ rest) e m ok out final) :
    if fits .mul x y then
      ∃ e' w, Extension e e' (frameProduct a b e.size).actions.length ∧
        Holds e' (frameProduct a b e.size).result w ∧
        w.toNat = x.toNat * y.toNat ∧ Evaluation p policy answer rest e' m ok out final
    else ok = false ∧ out = none ∧ final = m := by
  have high := binary l r h
  have step := test (fresh e _) (v := 0) (by rfl) high
  change ite (passes .mul x y) _ _ at step
  rw [guard_exact] at step
  split <;> simp_all only [Bool.false_eq_true,↓reduceIte,and_self]
  let last := (e.push #[some (.word (IR.Bin.mulHi.eval x y))]).push #[]
  have next := binary ((l.push _).push _) ((r.push _).push _) step
  refine ⟨_,_,(((Extension.refl e).push _).push _).push _,?_,exact_result (k := .mul) (by assumption),next⟩
  simpa [frameProduct,last] using fresh last (op .mul |>.eval x y)

theorem frameProduct_sound (l : Holds e a x) (r : Holds e b y)
    (h : Evaluation p policy answer ((frameProduct a b e.size).actions ++ rest) e m ok out final) :
    if fits .mul x y then
      ∃ e' w, Holds e' (frameProduct a b e.size).result w ∧
        w.toNat = x.toNat * y.toNat ∧ Evaluation p policy answer rest e' m ok out final
    else ok = false ∧ out = none ∧ final = m := by
  have result := frameProduct_prefix l r h
  split <;> simp only [*,↓reduceIte] at result
  · obtain ⟨e',w,_,rest⟩ := result
    exact ⟨e',w,rest⟩
  · exact result

/-- The quotient and remainder are produced together. Division by zero
    ends evaluation before either value can be observed. -/
theorem divide_prefix (l : Holds e a u) (r : Holds e b v)
    (h : Evaluation p policy answer (.divide a b :: rest) e m ok out final) :
    if v = 0 then ok = false ∧ out = none ∧ final = m
    else ∃ e' q r, Extension e e' 1 ∧ Holds e' (.value e.size 0) q ∧ Holds e' (.value e.size 1) r ∧
      q.toNat = u.toNat/v.toNat ∧ r.toNat = u.toNat%v.toNat ∧
      Evaluation p policy answer rest e' m ok out final := by
  have atDiv {pass row post} (s : Performed p policy e m (.divide a b) pass row post) :
      pass = (v != 0) ∧ row = #[some (.word (u/v)),some (.word (u%v))] ∧ post = m := by
    cases s; simp_all [Holds]
  cases h with
  | refused head =>
    obtain ⟨checked,_,rfl⟩ := atDiv head
    have zero : v = 0 := by simpa using checked.symm
    simp [zero]
  | next head next =>
    obtain ⟨checked,rfl,rfl⟩ := atDiv head
    have nonzero : v ≠ 0 := by simpa using checked.symm
    rw [if_neg nonzero]
    refine ⟨_,u/v,u%v,(Extension.refl e).push _,?_,?_,?_,?_,next⟩
    all_goals simp [Holds,Symbol.get]

theorem divide_sound (l : Holds e a u) (r : Holds e b v)
    (h : Evaluation p policy answer (.divide a b :: rest) e m ok out final) :
    if v = 0 then ok = false ∧ out = none ∧ final = m
    else ∃ e' q r, Holds e' (.value e.size 0) q ∧ Holds e' (.value e.size 1) r ∧
      q.toNat = u.toNat/v.toNat ∧ r.toNat = u.toNat%v.toNat ∧
      Evaluation p policy answer rest e' m ok out final := by
  have result := divide_prefix l r h
  split <;> simp only [*,↓reduceIte] at result
  · exact result
  · obtain ⟨e',q,r,_,rest⟩ := result
    exact ⟨e',q,r,rest⟩

theorem shifts (a b : UInt64) :
    (IR.Bin.shr.eval a b).toNat = a.toNat / 2^(b.toNat % 64) ∧
    (IR.Bin.shl.eval a b).toNat = (a.toNat * 2^(b.toNat % 64)) % 2^64 := by
  simp only [IR.Bin.eval,UInt64.toNat_shiftLeft,UInt64.toNat_shiftRight,UInt64.toNat_mod,
    UInt64.reduceToNat,Nat.mod_mod,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,and_self]

theorem shift_guard (a b : UInt64) :
    (IR.Cmp.le.eval b 63 && IR.Cmp.le.eval a (IR.Bin.shr.eval (UInt64.ofNat (2^64-1)) b)) = true ↔
      b.toNat < 64 ∧ a.toNat * 2^b.toNat < 2^64 := by
  simp only [Bool.and_eq_true,IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,(shifts _ b).1]
  have top : (UInt64.ofNat (2^64 - 1)).toNat = 2^64 - 1 := by decide
  rw [top]
  simp only [UInt64.reduceToNat]
  by_cases shift : b.toNat < 64
  · rw [Nat.mod_eq_of_lt shift, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    omega
  · omega

end Arithmetic
end Vive.Compiler.Correspondence
