-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Assumptions

/-! Checked intervals for symbolic operands. Each comparison on a
    physical path contributes a fact. Its logical consequences can
    justify omitting a guard or folding a constant. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.IR

structure Limits (facts : Facts) (x : Term) where
  lo : Nat
  hi : Nat
  valid : ∀ {v}, facts.holds v → lo ≤ (x.eval v).toNat ∧ (x.eval v).toNat ≤ hi

namespace Limits

variable {facts : Facts} {x y : Term}

def word (facts : Facts) (x : Term) : Limits facts x :=
  ⟨0,2^64-1,fun {v} _ => by have := (x.eval v).toNat_lt; omega⟩

def exact (facts : Facts) (x : UInt64) : Limits facts (.lit x) :=
  ⟨x.toNat,x.toNat,fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩

def upper (b : Nat) (h : ∀ {v}, facts.holds v → (x.eval v).toNat ≤ b) : Limits facts x :=
  ⟨0,min b (2^64-1),fun {v} hv => by have := (x.eval v).toNat_lt; have := h hv; omega⟩

def restrict (r : Limits facts x) (t : Test) (known : facts.entails t) : Limits facts x :=
  if h : t.left = x then
    match lit : t.right.literal? with
    | none => r
    | some b =>
      if neq : t.relation = .different then
        let low := if b.toNat = r.lo then r.lo+1 else r.lo
        let high := if b.toNat = r.hi then r.hi-1 else r.hi
        ⟨low,high,fun {v} f => by
          have seen := known v f
          simp only [Test.holds,neq,WordRelation.holds,h,Term.read_literal lit] at seen
          obtain ⟨l,u⟩ := r.valid f
          dsimp only [low,high]
          split <;> split <;> omega⟩
      else
      let lo := t.relation.lowerBound b.toNat
      let hi := t.relation.upperBound b.toNat
      ⟨max r.lo lo, min r.hi hi,fun {v} f => by
        have seen := known v f
        unfold Test.holds at seen
        rw [h,Term.read_literal lit] at seen
        obtain ⟨l,u⟩ := r.valid f
        have left := WordRelation.lower_sound seen
        have right := WordRelation.upper_sound seen (x.eval v).toNat_lt
        omega⟩
  else r

private def applyFacts (r : Limits facts x) (more : List Test) (sub : more ⊆ facts.rules) : Limits facts x :=
  match more with
  | [] => r
  | t :: rest =>
    have known : facts.entails t := fun _ hv => hv t (sub (List.mem_cons_self ..))
    let previous := applyFacts r rest (fun _ h => sub (List.mem_cons_of_mem _ h))
    let b := previous.restrict t known
    b.restrict t.flip (fun v hv => Test.holds_flip (known v hv))

def withFacts (r : Limits facts x) : Limits facts x := r.applyFacts (facts.about x x) (facts.relevant x x)

private def below (x y : Term) (t : Test) :=
  t.left = x ∧ t.right = y ∧ t.relation.impliesLE = true
private instance : Decidable (below x y t) := by unfold below; infer_instance

private theorem ordered {t : Test} (h : below x y t) (ok : t.holds v) :
    (x.eval v).toNat ≤ (y.eval v).toNat := by
  obtain ⟨rfl,rfl,h⟩ := h
  exact WordRelation.le_of_edge ok h

private def order (lx : Limits facts x) (ly : Limits facts y) :
    Option (PLift (∀ v, facts.holds v → x.eval v ≤ y.eval v)) :=
  if range : lx.hi ≤ ly.lo then some ⟨fun _ seen =>
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans (lx.valid seen).2 (Nat.le_trans range (ly.valid seen).1))⟩
  else if path : ∃ t ∈ facts.about x y, below x y t ∨ below x y t.flip then
    some ⟨fun _ seen => by
      apply UInt64.le_iff_toNat_le.mpr
      obtain ⟨t,h,e|e⟩ := path
      · exact ordered e (seen t (facts.relevant x y h))
      · exact ordered e (Test.holds_flip (seen t (facts.relevant x y h)))⟩
  else none

private theorem bit_xor (x y : UInt64) (a : x.toNat ≤ 1) (b : y.toNat ≤ 1) :
    (Bin.xor.eval x y).toNat ≤ 1 := by
  have xs : x = 0 ∨ x = 1 := by simp only [←UInt64.toNat_inj,UInt64.reduceToNat]; omega
  have ys : y = 0 ∨ y = 1 := by simp only [←UInt64.toNat_inj,UInt64.reduceToNat]; omega
  rcases xs with rfl|rfl <;> rcases ys with rfl|rfl <;> decide

private def sum (lx : Limits facts x) (ly : Limits facts y) : Limits facts (.bin .add x y) :=
  if exact_ : lx.hi+ly.hi < 2^64 then
    ⟨lx.lo+ly.lo,lx.hi+ly.hi,fun f => by
      have := lx.valid f
      have := ly.valid f
      simp only [Term.eval,Bin.eval,UInt64.toNat_add]
      omega⟩
  else word _ _

private theorem divide_le {a b c : Nat} (h : a ≤ b) : a/c ≤ b/c := by
  cases c with
  | zero => simp
  | succ c => exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) h)

private def shr (lx : Limits facts x) (ly : Limits facts y) : Limits facts (.bin .shr x y) :=
  if fixed : ly.lo = ly.hi then
    let factor := 2^(ly.lo%64)
    ⟨lx.lo/factor,lx.hi/factor,fun {v} f => by
      have key : (y.eval v).toNat = ly.lo := by have := ly.valid f; omega
      simp only [Term.eval,(Arithmetic.shifts _ _).1,key]
      obtain ⟨a,b⟩ := lx.valid f
      exact ⟨divide_le a,divide_le b⟩⟩
  else if small : ly.hi < 64 then
    ⟨lx.lo / 2^ly.hi,lx.hi,fun {v} f => by
      have a := lx.valid f
      have b := ly.valid f
      have count : (y.eval v).toNat < 64 := by omega
      have k : 2 ^ (y.eval v).toNat ≤ 2 ^ ly.hi := Nat.pow_le_pow_right (by decide) b.2
      simp only [Term.eval,(Arithmetic.shifts _ _).1,Nat.mod_eq_of_lt count]
      exact ⟨Nat.le_trans (divide_le a.1) (Nat.div_le_div_left k (Nat.pow_pos (by decide))),
        Nat.le_trans (Nat.div_le_self ..) a.2⟩⟩
  else upper lx.hi (fun f => by
    simp only [Term.eval,(Arithmetic.shifts _ _).1]
    exact Nat.le_trans (Nat.div_le_self ..) (lx.valid f).2)

private def shl (lx : Limits facts x) (ly : Limits facts y) : Limits facts (.bin .shl x y) :=
  let factor := 2^(ly.lo%64)
  if fixed : ly.lo = ly.hi ∧ lx.hi * factor < 2^64 then
    ⟨lx.lo*factor,lx.hi*factor,fun {v} f => by
      have key : (y.eval v).toNat = ly.lo := by have := ly.valid f; omega
      simp only [Term.eval,(Arithmetic.shifts _ _).2,key]
      obtain ⟨left,right⟩ := lx.valid f
      have a := Nat.mul_le_mul_right factor left
      have b := Nat.mul_le_mul_right factor right
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt b fixed.2)]
      exact ⟨a,b⟩⟩
  else word _ _

def binary (op : Bin) (lx : Limits facts x) (ly : Limits facts y) : Limits facts (.bin op x y) :=
  match op with
  | .add => sum lx ly
  | .sub =>
    match order ly lx with
    | none => word _ _
    | some h => ⟨lx.lo-ly.hi,lx.hi-ly.lo,fun v => by
        have := lx.valid v
        have := ly.valid v
        simp only [Term.eval,Bin.eval,UInt64.toNat_sub_of_le _ _ (h.down _ v)]
        omega⟩
  | .mul => upper (lx.hi * ly.hi) (fun f => by
      have h := Nat.mul_le_mul (lx.valid f).2 (ly.valid f).2
      simp only [Term.eval,Bin.eval,UInt64.toNat_mul]
      omega)
  | .mulHi => upper ((lx.hi * ly.hi) / 2^64) (fun f => by
      have h := Nat.mul_le_mul (lx.valid f).2 (ly.valid f).2
      simp [Term.eval,Bin.eval]
      omega)
  | .xor =>
    if bits : lx.hi ≤ 1 ∧ ly.hi ≤ 1 then upper 1 (fun f =>
      bit_xor _ _ (Nat.le_trans (lx.valid f).2 bits.1) (Nat.le_trans (ly.valid f).2 bits.2))
    else word _ _
  | .band => upper (min lx.hi ly.hi) (fun {v} f => by
      have := lx.valid f
      have := ly.valid f
      simp only [Term.eval,Bin.eval,UInt64.toNat_and]
      have l := Nat.and_le_left (n := (x.eval v).toNat) (m := (y.eval v).toNat)
      have r := Nat.and_le_right (n := (x.eval v).toNat) (m := (y.eval v).toNat)
      omega)
  | .shl => shl lx ly
  | .shr => shr lx ly
  | _ => word _ _

def divide (rem : Bool) (lx : Limits facts x) (ly : Limits facts y) : Limits facts (.quotient rem x y) :=
  if pos : 0 < ly.lo then
    if yes : rem = true then
      upper (min lx.hi (ly.hi - 1)) (fun {v} f => by
        have lower := (ly.valid f).1
        have bound := (ly.valid f).2
        have small := Nat.mod_lt (x.eval v).toNat (Nat.lt_of_lt_of_le pos lower)
        have le := Nat.le_trans (Nat.mod_le (x.eval v).toNat (y.eval v).toNat) (lx.valid f).2
        simp only [Term.eval,div,yes,if_true,UInt64.toNat_mod]
        omega)
    else
      upper (lx.hi / ly.lo) (fun {v} f => by
        simp only [Term.eval,div,yes,if_false,UInt64.toNat_div]
        apply Nat.le_trans (Nat.div_le_div_left (ly.valid f).1 pos)
        exact (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (Nat.div_mul_le_self ..) (lx.valid f).2))
  else
    upper lx.hi (fun f => by
      cases rem <;> simp [Term.eval,div]
      · exact Nat.le_trans (Nat.div_le_self ..) (lx.valid f).2
      · exact Nat.le_trans (Nat.mod_le ..) (lx.valid f).2)

def select (lx : Limits facts x) (ly : Limits facts y) : Limits facts (.select r a b x y) :=
  ⟨min lx.lo ly.lo,max lx.hi ly.hi,fun f => by
    have := lx.valid f
    have := ly.valid f
    simp only [Term.eval]
    split <;> omega⟩

def infer (facts : Facts) : (t : Term) → Limits facts t
  | .lit w => exact facts w
  | .input i => (word facts (.input i)).withFacts
  | .count side x => (upper (x := .count side x) 64 (fun {v} _ => side.count_le (x.eval v))).withFacts
  | .bin op x y => (binary op (infer facts x) (infer facts y)).withFacts
  | .quotient b x y => (divide b (infer facts x) (infer facts y)).withFacts
  | .select _ _ _ x y => (select (infer facts x) (infer facts y)).withFacts

end Limits

end Vive.Compiler.Correspondence.Lexical
