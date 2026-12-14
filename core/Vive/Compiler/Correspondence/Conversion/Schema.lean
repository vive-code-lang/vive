-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Actions

/-!
# Numerical library interfaces and formulas

The schema specifies the number and type of live input operands, a
vacant output and the decision tree for its public result. The signed
conversion interprets the word in two's complement at either precision.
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

def Truncation.tree (p : Precision) (d : IntDomain) : Tree :=
  let x := match p with
    | .binary32 => Term.bin .band (.input 0) (.lit 0xffffffff)
    | .binary64 => Term.input 0
  .branch (Truncation.test p d x) (.accept (Truncation.value p d x)) .reject

def Truncation.schema (p : Precision) (ty : Ty) (d : IntDomain) : Schema :=
  ⟨.fp p,ty,Truncation.tree p d⟩

def signed (p : Precision) : Schema :=
  ⟨.word, .fp p, .accept (.fp p (.ofInt ⟨true,.u64⟩ (.input 0)))⟩

end Vive.Compiler.Correspondence.Conversion
