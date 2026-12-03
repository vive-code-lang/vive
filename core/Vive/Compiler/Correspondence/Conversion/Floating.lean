-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Schema

/-!
# Single-operation numerical schemas

These expressions specify a typed binary operation, fused
multiply-add, and a word-carried square root with precision
admission. The family is independent of worker and slot names.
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

def sqrt (p : Precision) : Schema :=
  let result := Tree.accept (.encoded p (.sqrt (operand 0)))
  let tree := match limits p (.input 0) with
    | some test => Tree.branch test result .reject
    | none => result
  ⟨.word, .word, tree⟩

end Floating

end Vive.Compiler.Correspondence.Conversion
