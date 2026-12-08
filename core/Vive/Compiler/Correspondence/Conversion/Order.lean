-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Schema

/-!
# Result expressions of the binary32 and binary64 comparison families

These terms capture the selections in the ordinary workers and
their shared key helper. The comparison keys reflect negative
magnitudes about zero. Extrema use a key that places negative zero
one step below positive zero. Sentinels for unordered inputs vary
with their operand positions and the requested operation.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Core
open Lexical (Term Test)
open Vive.IEEE (Precision)

namespace Order

inductive Operation where
  | eq
  | lt
  | le
  | min
  | max
  deriving DecidableEq, Repr

namespace Terms

def mask (p : Precision) := Term.lit ((2^p.width-1 : Nat).toUInt64)
def sign (p : Precision) := Term.lit ((2^(p.width-1) : Nat).toUInt64)
def infinity (p : Precision) := Term.lit ((p.special*p.unit).toUInt64)
def nan (p : Precision) := Term.lit ((IEEE.quietNaN p).toNat.toUInt64)
def bits (p : Precision) (raw : Term) := Term.bin .band raw (mask p)
def magnitude (p : Precision) (x : Term) := Term.bin .band x (.bin .sub (sign p) (.lit 1))

def lt (x y yes no : Term) := Term.choose (Test.ofCmp .lt x y) yes no
def eq (x y yes no : Term) := Term.choose (Test.ofCmp .eq x y) yes no

def compareKey (p : Precision) (x u distinct : Term) :=
  let pos := Term.bin .xor x (sign p)
  let adjust := eq distinct (.lit 0) (.lit 0) (.lit 1)
  let neg := bits p (.bin .sub (.bin .sub (.lit 0) x) adjust)
  lt (infinity p) (magnitude p x) u (Term.choose (Test.ofCmp .le (sign p) x) neg pos)

def rank (p : Precision) (x : Term) :=
  Term.bin .xor x (lt x (sign p) (sign p) (mask p))

def unrank (p : Precision) (x : Term) :=
  Term.bin .xor x (lt x (sign p) (mask p) (sign p))

def orderedKey (p : Precision) (x u : Term) := compareKey p x u (.lit 0)
def numberKey (p : Precision) (x u : Term) := compareKey p (bits p x) u (.lit 1)

def equal (p : Precision) (x y : Term) :=
  let both := magnitude p (.bin .bor x y)
  let ordered := lt (infinity p) (magnitude p x) (.lit 0) (.lit 1)
  eq x y ordered (eq both (.lit 0) (.lit 1) (.lit 0))

def before (p : Precision) (ties : Bool) (x y : Term) :=
  let a := orderedKey p x (mask p)
  let b := orderedKey p y (.lit 0)
  if ties then lt b a (.lit 0) (.lit 1) else lt a b (.lit 1) (.lit 0)

def extremum (p : Precision) (upper : Bool) (x y : Term) :=
  let sentinel := if upper then Term.lit 0 else mask p
  let a := numberKey p x sentinel
  let b := numberKey p y sentinel
  let other := eq b sentinel (nan p) y
  if upper then lt b a x other else lt a b x other

def formula (p : Precision) (x y : Term) : Operation → Term
  | .eq => equal p x y
  | .lt => before p false x y
  | .le => before p true x y
  | .min => extremum p false x y
  | .max => extremum p true x y

end Terms

def compareKey (p : Precision) : Schema 3 :=
  ⟨.word, .word, .accept (.word (Terms.compareKey p (Terms.bits p (.input 0)) (.input 1) (.input 2)))⟩

def sortKey (p : Precision) : Schema :=
  ⟨.word, .word, .accept (.word (Terms.rank p (Terms.bits p (.input 0))))⟩

def fromSortKey (p : Precision) : Schema :=
  ⟨.word, .word, .accept (.word (Terms.unrank p (Terms.bits p (.input 0))))⟩

def schema (p : Precision) (op : Operation) : Schema 2 :=
  ⟨.word, .word, .accept (.word (Terms.formula p (Terms.bits p (.input 0)) (Terms.bits p (.input 1)) op))⟩

end Order

end Vive.Compiler.Correspondence.Conversion
