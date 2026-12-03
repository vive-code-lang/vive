-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Progress

/-! Correctness of the two word operations in
    `surface/spec/examples/checked-division.vive`. A certificate identifies
    the parameter positions and the source-level action. The compiler's
    expression validator relates that action to the allocated instructions. -/

namespace ViveProofs.Examples.Division

open Vive.Core Reference Reference.Machine
open Vive.Compiler.Correspondence

/-- Divide input 0 by input 1. Row 1 holds the quotient and remainder. -/
def body (rem : Bool) : Meaning :=
  ⟨[.divide (.value 0 0) (.value 0 1)], .value 1 (if rem then 1 else 0)⟩

structure Certificate (rem : Bool) (source : Expression.Source) (proc : CheckedProc) where
  translation : Expression.Certificate source proc
  arity : source.fn.params.size = 2
  agreement : translation.body = body rem

def inputs (a b : UInt64) : Slots := #[some (.word a),some (.word b),none]

/-- The selected operator's public scalar result. Zero refuses before a
    result can be returned. -/
def answer (rem : Bool) (a b : UInt64) : Option UInt64 :=
  if b = 0 then none else some (if rem then a % b else a / b)

/-- Every evaluation of the certified source action has the specified
    public result and preserves the entire initial memory. -/
theorem evaluation (h : Evaluation p policy (body rem).result (body rem).actions
    #[inputs a b] initial ok value final) :
    ok = (answer rem a b).isSome ∧ value = (answer rem a b).map Value.word ∧ final = initial := by
  have divide {pass row mem} (step : Performed p policy #[inputs a b] initial
      (.divide (.value 0 0) (.value 0 1)) pass row mem) :
      pass = (b != 0) ∧ row = #[some (.word (a/b)),some (.word (a%b))] ∧ mem = initial := by
    cases step
    simp_all [Symbol.get,inputs]
  cases h with
  | refused step =>
    obtain ⟨zero,_,rfl⟩ := divide step
    have : b = 0 := by simpa using zero.symm
    simp [answer,this]
  | next step tail =>
    obtain ⟨nz,rfl,rfl⟩ := divide step
    have hne : b ≠ 0 := by simpa using nz.symm
    cases tail
    cases rem <;> simp_all [Symbol.get,body,answer]

/-- Public words are read from slot 2 on success. The underlying slots
    and return flag stay fixed once the machine has enough instruction fuel. -/
def Returns (p : Checked) (policy : RunPolicy) (proc : CheckedProc) (mem : Memory)
    (a b : UInt64) (value : Option UInt64) : Prop :=
  ∃ cost slots, (∀ extra, exec p policy (extra + cost) (frame proc (inputs a b)) [] mem =
      .ok (.returned value.isSome slots,mem)) ∧
    (if value.isSome then slots[2]! else none) = value.map Value.word

/-- At any fuel where the machine returns, it agrees with the source
    interpretation and preserves the memory. -/
theorem outcome (cert : Certificate rem source proc)
    (ran : exec p policy fuel (frame proc (inputs a b)) [] mem = .ok (.returned ok slots,final)) :
    ok = (answer rem a b).isSome ∧ (if ok then slots[2]! else none) =
      (answer rem a b).map Value.word ∧ final = mem := by
  obtain ⟨_,evaluated⟩ := cert.translation.run (by simp [inputs,cert.arity])
    (by simp [inputs,cert.arity]) ran
  rw [cert.agreement,cert.arity] at evaluated
  exact evaluation evaluated

/-- The procedure always terminates. It refuses exactly on divisor zero. -/
theorem executes (cert : Certificate rem source proc) (p : Checked) (policy : RunPolicy)
    (mem : Memory) (a b : UInt64) : Returns p policy proc mem a b (answer rem a b) := by
  have words : Words source.fn.params.size (inputs a b) := by
    intro i bound
    rw [cert.arity] at bound
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
  obtain ⟨cost,ok,slots,done,_⟩ := cert.translation.progress (p := p) (policy := policy) (m := mem)
    (by simp [cert.agreement,body,Action.pure]) (by simp [inputs,cert.arity]) words
    (by simp [inputs,cert.arity])
  obtain ⟨rfl,value,_⟩ := outcome cert (done 0)
  exact ⟨cost,slots,done,value⟩

/-- For positive divisors, both certified exports return and their
    mathematical values satisfy Euclidean division over the naturals. -/
theorem euclidean (quotCert : Certificate false sourceQ procQ)
    (remCert : Certificate true sourceR procR) (p : Checked) (policy : RunPolicy)
    (mem : Memory) (a b : UInt64) (nz : b ≠ 0) :
    ∃ q r : UInt64, Returns p policy procQ mem a b (some q) ∧
      Returns p policy procR mem a b (some r) ∧
      b.toNat * q.toNat + r.toNat = a.toNat ∧ r.toNat < b.toNat := by
  refine ⟨a/b,a%b,?_,?_,?_,?_⟩
  · simpa [answer,nz] using executes quotCert p policy mem a b
  · simpa [answer,nz] using executes remCert p policy mem a b
  · simpa using Nat.div_add_mod a.toNat b.toNat
  · rw [UInt64.toNat_mod]
    apply Nat.mod_lt
    have : b.toNat ≠ 0 := by simpa [←UInt64.toNat_inj] using nz
    omega

end ViveProofs.Examples.Division
