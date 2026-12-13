-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Terms
import Vive.Core.Reference.State
import Vive.Core.IR.Program
import Vive.IEEE

/-!
# Expressions for word and IEEE conversions

Each symbolic value denotes a computation on the original input
encodings. The lexical word language represents integer identities,
bit manipulation and comparisons. An IEEE expression starts from
raw bits or a converted integer and preserves the precision
of each floating operation. Exporting an input's raw representation
gives a word term on which later comparisons can operate.

A decision tree describes the public outcome, either refusal or
a selected expression of the declared physical type. Program
counters and private local names have been eliminated from the tree.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Core Reference
open IEEE (Precision Raw)
open Lexical (Term Test)

inductive FloatTerm where
  | pattern (value : Term)
  | ofInt (rep : IntRep) (value : Term)
  | convert (src : Precision) (value : FloatTerm)
  | neg (value : FloatTerm)
  | sqrt (value : FloatTerm)
  | binary (fn : IEEE.Binary) (x y : FloatTerm)
  | fma (x y z : FloatTerm)
  deriving DecidableEq

def FloatTerm.eval (v : Lexical.Inputs) (p : Precision) : FloatTerm → Raw p
  | .pattern t => BitVec.ofNat p.width (t.eval v).toNat
  | .ofInt rep t => IEEE.ofInt p (rep.decode (t.eval v))
  | .convert src t => IEEE.convert src p (t.eval v src)
  | .neg t => IEEE.negate p (t.eval v p)
  | .sqrt t => IEEE.sqrt p (t.eval v p)
  | .binary op x y => op.apply p (x.eval v p) (y.eval v p)
  | .fma x y z => IEEE.fma p (x.eval v p) (y.eval v p) (z.eval v p)

/-- Whether a result may carry a quiet NaN chosen by arithmetic. -/
def FloatTerm.variableNaN : FloatTerm → Bool
  | .pattern .. | .ofInt .. => false
  | .neg t => t.variableNaN
  | _ => true

inductive Expression where
  | word (value : Term)
  | fp (p : Precision) (value : FloatTerm)
  | encoded (p : Precision) (value : FloatTerm)
  | octet (value : Term)
  deriving DecidableEq

def Expression.eval (v : Lexical.Inputs) : Expression → Value
  | .word t => .word (t.eval v)
  | .fp p t => .fp p (t.eval v p)
  | .encoded p t => .word (t.eval v p).toNat.toUInt64
  | .octet t => .octet (t.eval v).toUInt8

def Expression.bits (p : Precision) : FloatTerm → Expression
  | .pattern t => .word (match p with | .binary64 => t | .binary32 => .bin .band t (.lit 0xffffffff))
  | value => .encoded p value

def Expression.input (i : Nat) : Ty → Option Expression
  | .word => some (.word (.input i))
  | .octet => some (.octet (.input i))
  | .integer d => some (if d.storage == .octet then .octet (.input i) else .word (.input i))
  | .fp p => some (.fp p (.pattern (.input i)))
  | _ => none

abbrev Table := Array (Option Expression)

def Table.get (symbols : Table) (i : Nat) := symbols[i]?.join

def Table.word? (t : Table) : Arg → Option Term
  | .lit w => some (.lit w)
  | .reg i => match t.get i with
    | some (.word x) => some x
    | _ => none

def Table.integer? (t : Table) (arg : Arg) :=
  t.word? arg <|> do
    let .reg i := arg | none
    let some (.octet x) := t.get i | none
    return .extend IntDomain.octet.rep x

def widen (r : IntRep) (x : Term) := if r.width = .u64 then x else .extend r x

def Table.float? (t : Table) (p : Precision) (i : Nat) : Option FloatTerm :=
  match t.get i with
  | some (.fp q value) => if p = q then some value else none
  | _ => none

def initial (q : CheckedProc) : Table := Array.ofFn fun i : Fin q.decl.slots.length => do
  let s ← q.decl.args[i.val]?
  guard s.live
  Expression.input i s.ty

def inputs (slots : Slots) : Lexical.Inputs := fun i =>
  match slots[i]?.join with
  | some (.word w) => w
  | some (.octet b) => b.toUInt64
  | some (.fp _ v) => v.toNat.toUInt64
  | _ => 0

inductive Tree where
  | reject
  | accept (value : Expression)
  | branch (test : Test) (yes no : Tree)
  deriving DecidableEq

def Tree.eval (v : Lexical.Inputs) : Tree → Option Value
  | .reject => none
  | .accept t => some (t.eval v)
  | .branch c y n => if c.holds v then y.eval v else n.eval v

end Vive.Compiler.Correspondence.Conversion
