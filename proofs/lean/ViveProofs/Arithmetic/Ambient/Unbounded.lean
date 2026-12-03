-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Rounding

/-!
# Detecting overflow and tininess before exponent restriction

The exact ratio determines a binade with no exponent limits. Rounding
at the format's precision can advance its exponent by one. Overflow
compares this rounded exponent with the last finite binade. Tininess
compares either the exact or the rounded exponent with the first
normal binade, according to the selected detection policy. Both
comparisons happen before applying the subnormal spacing.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Floating
variable {t : Int}

inductive Tininess where
  | before | after
  deriving DecidableEq, Repr

def Unbounded (p : Precision) (dir : Direction) (n d : Nat) (t e : Int) (q : Nat) :=
  Binade n d (e - t) ∧ ScaledCell dir n d (gridShift p t e) q

theorem Unbounded.unique (hd : 0 < d) (a : Unbounded p dir n d t e q) (b : Unbounded p dir n d t f r) :
    e = f ∧ q = r := by
  have eq := a.1.unique b.1
  cases (show e = f by omega)
  exact ⟨rfl,Cell.unique a.2 (Nat.mul_pos hd (Nat.two_pow_pos _)) b.2⟩

theorem Unbounded.range (h : Unbounded p dir n d t e q) (hd : 0 < d) : p.unit ≤ q ∧ q ≤ 2*p.unit := by
  let shift := gridShift p t e
  have lo := h.1.1
  have hi := h.1.2
  have a : e - t = (p.fractionBits : Int) - shift := by dsimp [shift,gridShift]; omega
  have b : e - t + 1 = (↑(p.fractionBits+1) : Int) - shift := by dsimp [shift,gridShift]; omega
  rw [a, below_scaled] at lo
  rw [b, below_scaled, Nat.pow_succ] at hi
  have positive := Nat.mul_pos hd (Nat.two_pow_pos (-shift).toNat)
  refine ⟨Cell.ge h.2 positive (Nat.le_of_not_gt lo), Cell.le h.2 positive ?_⟩
  rw [Nat.mul_comm 2]
  exact Nat.le_of_lt hi

def carried (p : Precision) (e : Int) (q : Nat) : Int := if q = 2*p.unit then e+1 else e

def detected (p : Precision) (how : Tininess) (e : Int) (q : Nat) :=
  match how with
  | .before => e
  | .after => carried p e q

def Full (p : Precision) (dir : Direction) (n d : Nat) (t : Int) (test : Int → Nat → Prop) :=
  0 < n ∧ ∃ e q, Unbounded p dir n d t e q ∧ test e q

def unbounded (p : Precision) (dir : Direction) (n d : Nat) (t : Int) :=
  let e := logRatio n d + t
  (e,scaled dir n d (gridShift p t e))

theorem unbounded_spec (hn : 0 < n) (hd : 0 < d) :
    let a := unbounded p dir n d t
    Unbounded p dir n d t a.1 a.2 := by
  simp only [unbounded, Unbounded, Int.add_sub_cancel, ← scaled_iff hd, and_true]
  exact logRatio_binade hn hd

def full (p : Precision) (dir : Direction) (n d : Nat) (t : Int) (test : Int → Nat → Bool) :=
  let a := unbounded p dir n d t
  0 < n && test a.1 a.2

theorem full_iff (hd : 0 < d) :
    full p dir n d t test ↔ Full p dir n d t (fun e q => test e q = true) := by
  simp only [full, Bool.and_eq_true, decide_eq_true_eq, Full]
  constructor
  · rintro ⟨hn,hit⟩
    exact ⟨hn,_,_,unbounded_spec hn hd,hit⟩
  · rintro ⟨hn,e,q,spec,hit⟩
    obtain ⟨rfl,rfl⟩ := spec.unique hd (unbounded_spec hn hd)
    exact ⟨hn,hit⟩

def Overflow (p : Precision) (dir : Direction) (n d : Nat) (t : Int) :=
  Full p dir n d t (fun e q => p.bias < carried p e q)

def Tiny (p : Precision) (how : Tininess) (dir : Direction) (n d : Nat) (t : Int) :=
  Full p dir n d t (fun e q => detected p how e q < 1-p.bias)

def overflow (p : Precision) (dir : Direction) (n d : Nat) (t : Int) :=
  full p dir n d t (fun e q => p.bias < carried p e q)

def tiny (p : Precision) (how : Tininess) (dir : Direction) (n d : Nat) (t : Int) :=
  full p dir n d t (fun e q => detected p how e q < 1-p.bias)

theorem overflow_iff (hd : 0 < d) : overflow p dir n d t ↔ Overflow p dir n d t := by
  simp only [overflow, full_iff hd, Overflow, decide_eq_true_eq]

theorem tiny_iff (hd : 0 < d) : tiny p how dir n d t ↔ Tiny p how dir n d t := by
  simp only [tiny, full_iff hd, Tiny, decide_eq_true_eq]

theorem after_before (h : Tiny p .after dir n d t) : Tiny p .before dir n d t := by
  obtain ⟨hn,e,q,f,lt⟩ := h
  refine ⟨hn,e,q,f,?_⟩
  dsimp only [detected,carried] at *
  split at lt <;> omega

theorem tiny_overflow (hd : 0 < d) (h : Tiny p how dir n d t) : ¬Overflow p dir n d t := by
  obtain ⟨hn,e,q,f,lt⟩ := h
  rintro ⟨_,_,_,g,gt⟩
  obtain ⟨rfl,rfl⟩ := f.unique hd g
  have pos := bias_pos p
  cases how <;> simp only [detected,carried] at lt gt <;> omega

theorem overflow_result (hd : 0 < d) (h : Overflow p dir n d t) :
    round p dir s n d t = if dir = .floor then encode p (top p s) else infinity p s := by
  obtain ⟨hn,e,q,u,over⟩ := h
  change p.bias < carried p e q at over
  unfold carried at over
  have lo := bias_pos p
  have edge : 1-p.bias ≤ e := by split at over <;> omega
  have grid : Grid p n d t e := ⟨edge, Or.inr u.1.1, by
    rw [show e + 1 - t = e - t + 1 by omega]
    exact u.1.2⟩
  have high : p.bias < e ∨ e = p.bias ∧ q = 2*p.unit := by split at over <;> omega
  have sel := (round_iff hd).mpr (Rounds.positive (s := s) hn grid u.2 (.overflow high))
  rw [sel]
  simp only [emit,clip,and_true]
  split <;> rfl

end ViveProofs.Arithmetic.Ambient
