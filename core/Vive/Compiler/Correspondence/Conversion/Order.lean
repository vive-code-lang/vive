-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Schema

/-!
# Result expressions of the binary32 and binary64 comparison families

These terms capture the selections in the ordinary workers and
their shared key helper. The comparison keys reflect negative
magnitudes about zero. Extrema use one flip mask for both operands,
then resolve the two unordered cases.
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
  Term.choose (Test.ofCmp (if ties then .le else .lt) a b) (.lit 1) (.lit 0)

def flip (p : Precision) (y : Term) :=
  let high := Term.bin .shr (.bin .band y (sign p)) (.lit (p.width - 1).toUInt64)
  Term.bin .bor (sign p) (.bin .sub (.lit 0) high)

def flipped (p : Precision) (upper : Bool) (k x : Term) :=
  bits p (.bin .xor x (if upper then .bin .xor k (mask p) else k))

def extremum (p : Precision) (upper : Bool) (x y : Term) :=
  let order := flipped p upper (flip p y)
  let choose := lt (order x) (order y) x y
  let unordered := fun v => lt (infinity p) (magnitude p v)
  unordered y (unordered x (nan p) x) (unordered x y choose)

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
  let result := fun k => Tree.accept (.word (Terms.formula p (Terms.bits p (.input 0)) (Terms.bits p (.input 1)) k))
  let tree := match op with
    | .min | .max =>
      let minimum := if op = .min then 1 else 0
      .branch (Test.ofCmp .eq (.lit minimum) (.lit 0)) (result .max) (result .min)
    | _ => result op
  ⟨.word, .word, tree⟩

end Order

end Vive.Compiler.Correspondence.Conversion
