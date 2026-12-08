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
def result (f : α→Nat) (x : α) := Value.word (f x).toUInt64
private theorem delivered {schema : Schema n} {args : α → Vector UInt64 n} {f : α→Nat}
    (h : Law schema args f) (x : α) :
    schema.tree.eval (inputs (Arithmetic.Conversion.words (args x)))=some (result f x) := by
  obtain ⟨v,ok,eq⟩ := h.value x
  simpa [result,←eq] using ok
def numeric (args : α → Vector UInt64 n) (f : α → Value) (r : Request α) :=
  call r (args r.input).toList (f r.input)

private def read? {s : Schema n} {args : α → Vector UInt64 n} (carrier : s.input = .word)
    (value : ∀ x, s.tree.eval (inputs (Arithmetic.Conversion.words (args x))) = some (f x))
    (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (numeric args f) p q) := do
  let v ← s.program? p q
  if retains : ∀ i ∈ List.range n, (inspect p q s i).isSome then
    return ⟨⟨0+v.program.fuel,0⟩, by
      intro r
      let xs := (args r.input).toList
      have len : xs.length = n := by simp [xs]
      have eq : Arithmetic.Conversion.words (args r.input) = (xs.map word ++ [none]).toArray := by
        simp [Arithmetic.Conversion.words, Arithmetic.Conversion.tuple, xs, Function.comp_def]
      have valid := Arithmetic.Conversion.supply_words (rs:=p.records) v.interface carrier (args r.input)
      obtain ⟨ok,slots,ran,out⟩ := program (extra:=0) (policy:=r.policy) (m:=r.mem) v.program valid
      have h := value r.input
      rw [h] at out
      have yes : ok=true := out.1
      subst ok
      refine ⟨slots, ?_, prefWords ?_ ?_⟩
      · rw [eq] at ran
        exact ran
      · intro i bound
        have keep := (inspect p q s i).get (retains i (List.mem_range.mpr (len ▸ bound)))
        rw [← eq]
        exact kept keep valid (by rw [h]; rfl) ran
      · rw [len]
        exact out.2 rfl⟩
  none

def numeric? {s : Schema n} {args : α → Vector UInt64 n} (law : Law s args f) :=
  read? law.input (delivered law)

def unary? (h : Correct s fn) (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (one fn) p q) :=
  read? (args:=single) h.1 h.2 p q

def one? (h : WordLaw s f) := unary? (fn:=result f) ⟨h.input,delivered h⟩
def both (f : UInt64→UInt64→Nat) (a b : UInt64) := Value.word (f a b).toUInt64
def two? {s : Schema 2} (h : PairLaw s f) (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (two (both f)) p q) :=
  numeric? h p q
def signedResult (p : Vive.IEEE.Precision) (x : UInt64) := Value.fp p (Arithmetic.Floating.signedConvert p x)
theorem signedLaw (p : Vive.IEEE.Precision) : Correct (signed p) (signedResult p) :=
  ⟨rfl,fun x=>by rw [Arithmetic.Conversion.signed_expression,Arithmetic.Conversion.unary_word];rfl⟩
end Numbers

end ViveProofs.Libraries.Authored
