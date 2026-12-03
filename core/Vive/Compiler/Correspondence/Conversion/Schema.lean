-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Actions

/-!
# Numerical library interfaces and formulas

The schema specifies the number and type of live input operands, a
vacant output and the decision tree for its public result. The signed conversion uses
the high bit as the sign and modular subtraction for the unsigned
magnitude. The expression works at either result precision.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Core Reference
open IEEE (Precision Raw)
open Lexical (Term Test)

structure Schema (arity : Nat := 1) where
  input : Ty
  output : Ty
  tree : Tree

def parameter (s : Slot) := (s.ty, s.live)

abbrev Interface (d : Proc) (s : Schema n) := d.args.map parameter = List.replicate n (s.input, true) ++ [(s.output, false)]

/-- A numerical library has the indicated live inputs, one result
    parameter and the decision tree from its actual entry point. -/
structure Implements (q : CheckedProc) (s : Schema n) : Prop where
  interface : Interface q.decl s
  program : Computes q n s.tree

def Schema.check? (s : Schema n) (q : CheckedProc) : Option (PLift (Implements q s)) :=
  if api : Interface q.decl s then (recognize? q n s.tree).map (fun h => ⟨api, h.down⟩) else none

structure Verified (p : Checked) (q : CheckedProc) (s : Schema n) where
  interface : Interface q.decl s
  program : Program p q n s.tree

def Schema.program? (s : Schema n) (p : Checked) (q : CheckedProc) : Option (Verified p q s) :=
  if api : Interface q.decl s then (recognizeProgram? p q n s.tree).map (fun h => ⟨api, h⟩) else none

def signed (p : Precision) : Schema :=
  let input := Term.input 0
  let nonnegative := Test.ofCmp .lt input (.lit 0x8000000000000000)
  let magnitude := Term.bin .sub (.lit 0) input
  ⟨.word, .fp p, .branch nonnegative (.accept (.fp p (.ofWord input))) (.accept (.fp p (.neg (.ofWord magnitude))))⟩

end Vive.Compiler.Correspondence.Conversion
