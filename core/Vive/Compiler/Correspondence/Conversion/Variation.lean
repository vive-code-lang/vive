-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Actions

/-!
# Classifying numerical payloads across an optimized formula

At a fixed result every bit is determined by the reference
computation. If the result originates at arithmetic, the public
parameter may carry a selected quiet NaN in its declared typed
slot or as a word. The precision identifies which patterns are
quiet. A common class across all success leaves allows the
source and optimized formulas to differ while preserving their
sets of permitted results under the same reference observations.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Vive.Core
open Vive.IEEE (Precision Raw)

inductive Carrier where
  | typed
  | word
  deriving DecidableEq, Repr

def Carrier.value (c : Carrier) (p : Precision) (bits : Raw p) : Reference.Value :=
  match c with
  | .typed => .fp p bits
  | .word => .word bits.toNat.toUInt64

inductive Variation where
  | fixed
  | nan (c : Carrier) (p : Precision)
  deriving DecidableEq, Repr

def Carrier.variation (c : Carrier) (p : Precision) (expr : FloatTerm) :=
  if expr.variableNaN then Variation.nan c p else .fixed

def Expression.variation : Expression → Variation
  | .word _ | .octet _ => .fixed
  | .fp p t => Carrier.typed.variation p t
  | .encoded p t => Carrier.word.variation p t

private def first : Tree → Option Variation
  | .reject => none
  | .accept e => some e.variation
  | .branch _ a b => first a <|> first b

def Variation.applies (kind : Variation) : Tree → Bool
  | .reject => true
  | .accept e => kind == e.variation
  | .branch _ yes no => kind.applies yes && kind.applies no

structure Classified (p : Checked) (q : CheckedProc) (n : Nat) (kind : Variation) where
  tree : Tree
  program : Program p q n tree
  valid : kind.applies tree

def classified? (p : Checked) (q : CheckedProc) (n : Nat) : Option (Σ kind, Classified p q n kind) := do
  let ⟨tree, program⟩ ← readGuards p q n
  let v := (first tree).getD .fixed
  if h : v.applies tree then return ⟨v,tree,program,h⟩ else none

end Vive.Compiler.Correspondence.Conversion
