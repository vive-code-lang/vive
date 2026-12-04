-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Frame
import ViveProofs.Arithmetic.Conversion.Signed

/-! A verified numerical law and its retained operands
    determine every slot of the public successful return. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Numbers
open Reference Reference.Library
open Vive.Compiler.Correspondence.Conversion
open Arithmetic.Conversion (program unary single pair Law WordLaw PairLaw)
variable {p : Checked} {q : CheckedProc} {s : Schema}
abbrev Correct (s : Schema) (fn : UInt64→Value) :=
  s.input=.word ∧ ∀ x,s.tree.eval (inputs (unary (.word x)))=some (fn x)
def proof (verified : Verified p q s) (retain : Kept p q s 0) (h : Correct s fn) :
    Adapter.Implementation (one fn) p q where
  cost := ⟨0+verified.program.fuel,0⟩
  executes r := by
    let v := r.input
    let valid := Arithmetic.Conversion.supply_words (rs:=p.records) verified.interface h.1 (single v)
    have eq : s.tree.eval (inputs (Arithmetic.Conversion.words (single v)))=some (fn v) := h.2 v
    obtain ⟨ok,slots,ran,returned⟩ := program (extra:=0) (policy:=r.policy) (m:=r.mem) verified.program valid
    rw [eq] at returned
    have yes : ok=true := returned.1
    subst ok
    have first := kept retain valid (by rw [eq];rfl) ran
    exact ⟨slots,ran,pref1 first (returned.2 rfl)⟩
def unary? (h : Correct s fn) (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (one fn) p q) := do
  let cert ← s.program? p q
  let retain ← inspect p q s 0
  return proof cert retain h
def result (f : α→Nat) (x : α) := Value.word (f x).toUInt64
private theorem delivered {schema : Schema n} {args : α → Vector UInt64 n} {f : α→Nat}
    (h : Law schema args f) (x : α) :
    schema.tree.eval (inputs (Arithmetic.Conversion.words (args x)))=some (result f x) := by
  obtain ⟨v,ok,eq⟩ := h.value x
  simpa [result,←eq] using ok
def one? (h : WordLaw s f) := unary? (fn:=result f) ⟨h.input,delivered h⟩
def both (f : UInt64→UInt64→Nat) (a b : UInt64) := Value.word (f a b).toUInt64
def binary {s : Schema 2} (v : Verified p q s) (a : Kept p q s 0) (b : Kept p q s 1) (h : PairLaw s f) :
    Adapter.Implementation (two (both f)) p q where
  cost := ⟨0+v.program.fuel,0⟩
  executes r := by
    let valid := Arithmetic.Conversion.supply_words (rs:=p.records) v.interface h.input (pair r.input)
    obtain ⟨ok,slots,ran,returned⟩ := program (extra:=0) (policy:=r.policy) (m:=r.mem) v.program valid
    have h := delivered h r.input
    rw [h] at returned
    have yes : ok=true := returned.1
    subst ok
    have first := kept a valid (by rw [h];rfl) ran
    have second := kept b valid (by rw [h];rfl) ran
    exact ⟨slots,ran,pref2 first second (returned.2 rfl)⟩
def two? {s : Schema 2} (h : PairLaw s f) (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (two (both f)) p q) := do
  let v ← s.program? p q
  let a ← inspect p q s 0
  let b ← inspect p q s 1
  return binary v a b h
def signedResult (p : Vive.IEEE.Precision) (x : UInt64) := Value.fp p (Arithmetic.Floating.signedConvert p x)
theorem signedLaw (p : Vive.IEEE.Precision) : Correct (signed p) (signedResult p) :=
  ⟨rfl,fun x=>by rw [Arithmetic.Conversion.signed_expression,Arithmetic.Conversion.unary_word];rfl⟩
end Numbers

end ViveProofs.Libraries.Authored
