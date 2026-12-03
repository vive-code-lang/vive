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

def direct (p : Precision) (n : Nat) (formula : FloatTerm) : Schema n :=
  ⟨.fp p,.fp p,.accept (.fp p formula)⟩

def binary (p : Precision) (op : Binary) : Schema 2 :=
  direct p 2 (.binary op (operand 0) (operand 1))

def fma (p : Precision) : Schema 3 :=
  direct p 3 (.fma (operand 0) (operand 1) (operand 2))

def checkedWidth (p : Precision) (i : Nat) (body : Tree) :=
  match limits p (.input i) with
  | some test => Tree.branch test body .reject
  | none => body

def carried (p : Precision) (n : Nat) (formula : FloatTerm) : Schema n :=
  ⟨.word,.word,(List.range n).foldr (checkedWidth p) (.accept (.encoded p formula))⟩

def mixTerm := FloatTerm.binary .add (.binary .mul (operand 3) (operand 1)) (.binary .mul (operand 0) (operand 2))

def mix (p : Precision) := carried p 4 mixTerm

def sqrt (p : Precision) : Schema := carried p 1 (.sqrt (operand 0))

inductive Mode where
  | typed
  | words
  deriving DecidableEq, Repr

def Mode.form (mode : Mode) (p : Precision) (n : Nat) (term : FloatTerm) : Schema n :=
  match mode with
  | .typed => direct p n term
  | .words => carried p n term

private def formula? : Tree → Option FloatTerm
  | .accept (.fp _ t) | .accept (.encoded _ t) => some t
  | .branch _ yes _ => formula? yes
  | _ => none

structure Recovered (graph : Vive.Core.Checked) (q : Vive.Core.CheckedProc) (n : Nat) where
  mode : Mode
  precision : Precision
  formula : FloatTerm
  checked : Verified graph q (mode.form precision n formula)

def recoverAs (graph : Vive.Core.Checked) (q : Vive.Core.CheckedProc) (n : Nat) (p : Precision) (mode : Mode) :
    Option (Recovered graph q n) := do
  let shape := mode.form p n (operand 0)
  guard (Interface q.decl shape)
  let ⟨term, proof⟩ ← readProgram graph q n shape.tree
  let expr ← formula? term
  let schema := mode.form p n expr
  if valid : Interface q.decl schema ∧ term = schema.tree then
    return ⟨mode, p, expr, valid.1, valid.2 ▸ proof⟩
  else none

def recover? (graph : Vive.Core.Checked) (q : Vive.Core.CheckedProc) (n : Nat) :=
  [Precision.binary32, .binary64].findSome? fun p =>
    recoverAs graph q n p .typed <|> recoverAs graph q n p .words

end Floating

end Vive.Compiler.Correspondence.Conversion
