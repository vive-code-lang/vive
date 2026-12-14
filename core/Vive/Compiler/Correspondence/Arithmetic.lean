-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Trace

namespace Vive.Compiler.Correspondence
open Core Reference

namespace Arithmetic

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

private theorem literalLimit_exact (l : Holds e a x) (r : Holds e b y)
    (found : literalLimit k a b = some (arg,limit)) :
    ∃ z, Holds e arg z ∧ IR.Cmp.le.eval z limit = fits k x y := by
  have commutes : k ≠ .sub := by rintro rfl; cases found
  have bound (x y : UInt64) : IR.Cmp.le.eval x
      (if k = Arithmetic.add then 2^64 - 1 - y.toNat else (2^64 - 1) / max 1 y.toNat).toUInt64 = fits k x y := by
    apply Bool.eq_iff_iff.mpr
    cases k with
    | sub => contradiction
    | add =>
      have := y.toNat_lt
      simp [IR.Cmp.eval,UInt64.le_iff_toNat_le,fits]
      omega
    | mul =>
      have upper : (2^64 - 1) / max 1 y.toNat < UInt64.size :=
        Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by decide)
      simp only [reduceCtorEq,↓reduceIte,IR.Cmp.eval,fits,decide_eq_true_eq,UInt64.le_iff_toNat_le,
        Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt upper]
      rw [Nat.le_div_iff_mul_le (show 0 < max 1 y.toNat by omega),←Nat.mul_max_mul_left]
      have := x.toNat_lt
      omega
  simp only [literalLimit,commutes,↓reduceIte] at found
  split at found <;> cases found
  · cases r
    exact ⟨_,l,bound _ _⟩
  · cases l
    have eq : fits k y x = fits k x y := by cases k <;> simp_all [fits,Nat.add_comm,Nat.mul_comm]
    exact ⟨_,r,(bound _ _).trans eq⟩

private theorem ordered (l : Holds e a x) (r : Holds e b y)
    (left : Holds e c u) (right : Holds e d v) (guard : IR.Cmp.le.eval u v = fits k x y)
    (h : Evaluation p policy answer (.test .le c d :: .binary k.op a b :: rest) e m ok out final) :
    if fits k x y then
      ∃ e' w, Extension e e' 2 ∧ Holds e' (.value (e.size+1) 0) w ∧
        w.toNat = exactValue k x y ∧ Evaluation p policy answer rest e' m ok out final
    else ok = false ∧ out = none ∧ final = m := by
  have step := test left right h
  rw [guard] at step
  split <;> simp_all only [Bool.false_eq_true,↓reduceIte,and_self]
  have next := binary (l.push _) (r.push _) step
  refine ⟨_,_,((Extension.refl e).push _).push _,?_,exact_result (by assumption),next⟩
  simpa using fresh (e.push #[]) (k.op.eval x y)

/-- Interpret an operator in any larger source expression. Success resumes
    with the exact or modular answer. Overflow refuses before the suffix. -/
theorem stages_sound (l : Holds e a x) (r : Holds e b y)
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
    cases limit : literalLimit k a b with
    | some pair =>
      obtain ⟨arg,room⟩ := pair
      obtain ⟨v,value,pass⟩ := literalLimit_exact l r limit
      simp only [stages,limit,Bool.false_eq_true,↓reduceIte] at h ⊢
      by_cases full : room = (UInt64.size-1).toUInt64
      · have fits : fits k x y = true := by
          rw [← pass,full]
          simp [IR.Cmp.eval,UInt64.le_iff_toNat_le,UInt64.size]
          have := v.toNat_lt
          omega
        simp only [beq_iff_eq,full,fits,↓reduceIte] at h ⊢
        exact ⟨_,_,(Extension.refl e).push _,fresh e _,exact_result fits,binary l r h⟩
      · simp only [beq_iff_eq,full,↓reduceIte] at h ⊢
        exact ordered l r value rfl pass h
    | none =>
      simp only [stages,limit,Bool.false_eq_true,↓reduceIte] at h ⊢
      cases k with
      | add =>
        have step := test (l.push _) (fresh e _) (binary l r h)
        change ite (passes .add x y) _ _ at step
        rw [guard_exact] at step
        split <;> simp_all only [Bool.false_eq_true,↓reduceIte,and_self]
        exact ⟨_,_,((Extension.refl e).push _).push _,(fresh e _).push _,exact_result (k := .add) (by assumption),step⟩
      | sub => exact ordered l r r l (guard_exact .sub x y) h
      | mul =>
        have high := binary l r h
        have step := test (fresh e _) (v := 0) (by rfl) high
        change ite (passes .mul x y) _ _ at step
        rw [guard_exact] at step
        split <;> simp_all only [Bool.false_eq_true,↓reduceIte,and_self]
        let last := (e.push #[some (.word (IR.Bin.mulHi.eval x y))]).push #[]
        have next := binary ((l.push _).push _) ((r.push _).push _) step
        refine ⟨_,_,(((Extension.refl e).push _).push _).push _,?_,exact_result (k := .mul) (by assumption),next⟩
        simpa [stages,last] using fresh last (op .mul |>.eval x y)

/-- The quotient and remainder are produced together. Division by zero
    ends evaluation before either value can be observed. -/
theorem divide_sound (l : Holds e a u) (r : Holds e b v)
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
