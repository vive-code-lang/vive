-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Peeling.Trip
import ViveProofs.Renderer.Peeling.Transfer

/-! Reads of the two loop variables. Arithmetic with these unsigned
    operands uses the low 64 bits, including at the maximum value. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
variable {a : Address} {s : Store} {c : Trip}

abbrev word (n : Int) : Int := CType.u64.convert n

theorem mod_word (n : Int) : word n = n % (2^64) := rfl
theorem bounds (n : Int) : 0 ≤ word n ∧ word n < 2^64 := by rw [mod_word]; omega
theorem exact_word (lo : 0 ≤ n) (hi : n < 2^64) : word n = n := by rw [mod_word]; omega
@[simp] theorem idempotent (n : Int) : word (word n) = word n := exact_word (bounds n).1 (bounds n).2

def Reads (a : Address) (s : Store) (p : Place) (value : Int) :=
  ∃ n flag, s (a p) = some ⟨.u64,some n,flag⟩ ∧ word n = value

abbrev TripValue (c : Trip) (a : Address) (s : Store) (i n : Int) :=
  Reads a s c.index i ∧ Reads a s c.limit n

def Holds (b : Band) (a : Address) (s : Store) :=
  ∃ i n, TripValue b.counter a s i n ∧ b.low ≤ n-i ∧ n-i ≤ b.high

abbrev scope (s : Store) (a : Address) := (State.enter [] s).lookup a

theorem Reads.range (h : Reads a s p m) : 0 ≤ m ∧ m < 2^64 := by
  obtain ⟨n,_,_,rfl⟩ := h
  exact bounds n

theorem Reads.eval (h : Reads a s p m) : ∃ n, (operand p).eval (scope s a) ops = some ⟨.u64,n⟩ ∧ word n = m := by
  obtain ⟨n,b,got,eq⟩ := h
  exact ⟨n,by simp [operand,Expr.eval,scope,State.lookup,State.enter,got],eq⟩

private theorem seen (typed : Declared w s) (at_ : WordCell w p) :
    (operand p).eval (scope s w.address) ops = none ∨ ∃ v, Reads w.address s p v := by
  have loc := congrFun typed (w.address p)
  simp only [kinds,Worker.storage,Option.map_map,Function.comp_def] at loc
  have kind := loc.trans at_
  obtain ⟨cell,got,ty⟩ := Option.map_eq_some'.mp kind
  obtain ⟨_,value,b⟩ := cell
  cases ty
  cases value with
  | none => exact .inl (by simp [operand,Expr.eval,scope,State.lookup,State.enter,got])
  | some x => exact .inr ⟨_,x,b,got,rfl⟩

theorem measured (typed : Declared w s) (valid : c.Valid w) :
    c.test.eval (scope s w.address) ops = none ∨ ∃ i n, TripValue c w.address s i n := by
  rcases seen (ops := ops) typed valid.1 with missing | ⟨i,left⟩
  · exact .inl (by simp [Trip.test,Expr.eval,missing])
  rcases seen (ops := ops) typed valid.2.1 with missing | ⟨n,right⟩
  · exact .inl (by simp [Trip.test,Expr.eval,missing])
  exact .inr ⟨i,n,left,right⟩

theorem test (v : TripValue c a s i n) :
    c.test.eval (scope s a) ops = some (truth (decide (i < n))) := by
  obtain ⟨x,hx,rfl⟩ := v.1.eval (ops := ops)
  obtain ⟨y,hy,rfl⟩ := v.2.eval (ops := ops)
  simp only [Trip.test,Expr.eval,hx,hy]
  rfl

theorem difference (v : TripValue c a s i n) (inside : i ≤ n) :
    c.long.eval (scope s a) ops = some (truth (decide (n-i > 2))) := by
  have lo := v.1.range
  have hi := v.2.range
  have fit : word (n-i) = n-i := exact_word (by omega) (by omega)
  obtain ⟨x,hx,rfl⟩ := v.1.eval (ops := ops)
  obtain ⟨y,hy,rfl⟩ := v.2.eval (ops := ops)
  simp only [Trip.long,Expr.eval,hx,hy]
  change some (truth (decide (word (word (word y - word x)) > 2))) = _
  rw [idempotent,fit]

end ViveProofs.Renderer.Peeling
