-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Schema

/-!
# Numerical schemas for typed and word-carried arithmetic

These expressions specify typed arithmetic and word-carried
formulas with a width check for each operand. The family is independent of worker and slot names.
A checked source program can use these formulas directly or
through ordinary calls to selected numerical helpers.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Vive.IEEE (Precision Binary)

namespace Floating

def operand (i : Nat) := FloatTerm.pattern (.input i)

def binary (p : Precision) (op : Binary) : Schema 2 :=
  ⟨.fp p, .fp p, .accept (.fp p (.binary op (operand 0) (operand 1)))⟩

def fma (p : Precision) : Schema 3 :=
  ⟨.fp p, .fp p, .accept (.fp p (.fma (operand 0) (operand 1) (operand 2)))⟩

def checkedWidth (p : Precision) (i : Nat) (body : Tree) :=
  match limits p (.input i) with
  | some test => Tree.branch test body .reject
  | none => body

def carried (p : Precision) (n : Nat) (formula : FloatTerm) : Schema n :=
  ⟨.word,.word,(List.range n).foldr (checkedWidth p) (.accept (.encoded p formula))⟩

def mixTerm := FloatTerm.binary .add (.binary .mul (operand 3) (operand 1)) (.binary .mul (operand 0) (operand 2))

def mix (p : Precision) := carried p 4 mixTerm

def sqrt (p : Precision) : Schema :=
  let result := Tree.accept (.encoded p (.sqrt (operand 0)))
  let tree := match limits p (.input 0) with
    | some test => Tree.branch test result .reject
    | none => result
  ⟨.word, .word, tree⟩

end Floating

end Vive.Compiler.Correspondence.Conversion
