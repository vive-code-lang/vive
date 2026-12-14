-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Header.Source
import Vive.IEEE.Bits
import Vive.C.Reader

/-!
# Reading the two implementations of a raw-bit transfer

The builtin form casts its argument to the source type and bitcasts
it to the destination type. The function form declares a local of
the result type, copies the parameter into it by memcpy, and returns
that local. The reader tracks the identities of the parameter, local,
copy arguments and sizeof operand.

The object model uses eight-bit bytes with common byte order for the
corresponding unsigned integer and IEEE type. A copy transfers the
specified prefix of the object's bytes. A validated copy covers the
entire encoding. Both little and big endian layouts are supported.
-/

namespace Vive.C.Floating.Header

open IEEE (Precision Raw)

inductive Kind where
  | unsigned (p : Precision)
  | floating (p : Precision)
  deriving DecidableEq, Repr

def Kind.precision : Kind → Precision
  | .unsigned p | .floating p => p

def Kind.parse? : String → Option Kind
  | "uint32_t" => some (.unsigned .binary32)
  | "uint64_t" => some (.unsigned .binary64)
  | "float" => some (.floating .binary32)
  | "double" => some (.floating .binary64)
  | _ => none

def bytes (p : Precision) := p.width / 8

inductive Transfer where
  | builtin
  | memcpy (count : Nat)
  deriving Repr, DecidableEq

structure Cast where
  src : Kind
  dst : Kind
  transfer : Transfer
  deriving Repr, DecidableEq

abbrev Cast.Valid (x : Cast) (src dst : Kind) :=
  x.src = src ∧ x.dst = dst ∧ src.precision = dst.precision ∧
    (x.transfer = .builtin ∨ x.transfer = .memcpy (bytes src.precision))

/-- Require ordinary identifiers in the helper syntax. Tracking even
    subsequently undefined names accounts for expansion at declaration. -/
private def ordinary (source : Source) (text : String) : Option Scalar.Tokens := do
  let ts ← Scalar.Lexer.tokenize text
  guard (ts.all fun | .name n => !source.names.contains n | _ => true)
  return ts

open Vive.C.Read

private def kind : Read Kind := do
  liftM (Kind.parse? (← named))

private def builtin (source : Source) (text : String) : Option Cast := do
  guard (text.startsWith "(")
  let [.symbol "(", .name arg, .symbol ")", .name "__builtin_bit_cast", .symbol "(", .name dst, .symbol ",",
      .symbol "(", .name src, .symbol ")", .symbol "(", .name x, .symbol ")", .symbol ")"] ←
        ordinary source text | none
  guard (Scalar.Lexer.identifier arg && arg == x)
  return ⟨← Kind.parse? src, ← Kind.parse? dst, .builtin⟩

def Source.functionText (src : Source) (name : String) : Option String := do
  let starts := fun (line : String) =>
    ((line.toSubstring.dropWhile Scalar.Lexer.spaces).dropPrefix? "static".toSubstring).isSome &&
    match Scalar.Lexer.tokenize line with
    | some (.name "static" :: .name "inline" :: .name _ :: .name key :: .symbol "(" :: _) => key == name
    | _ => false
  let rest := src.lines.dropWhile (!starts ·)
  let body := rest.takeWhile (!·.endsWith "}")
  let last ← rest[body.length]?
  return String.intercalate "\n" (body ++ [last])

private def copy (src dst : Kind) (arg tmp : String) : Read Cast := do
  guard (Scalar.Lexer.identifier tmp && Scalar.Lexer.identifier arg &&
    tmp != "memcpy" && arg != "memcpy" && tmp != arg)
  equal (after "; memcpy(&" named) tmp
  equal (after ", &" named) arg
  let size ← after ", sizeof(" named
  equal (after ")); return" named) tmp
  skip "; }"
  let ty ← if size == tmp then pure dst else if size == arg then pure src else failure
  return ⟨src,dst,.memcpy (bytes ty.precision)⟩

private def memory (name : String) : Read Cast := do
  let dst ← after "static inline" kind
  equal named name
  let src ← after "(" kind
  let arg ← named
  equal (after ") {" kind) dst
  copy src dst arg (← named)

def Source.cast (src : Source) (name : String) : Option Cast := do
  if let some replacement := src.macros.lookup name then
    builtin src replacement
  else
    complete (memory name) (← ordinary src (← src.functionText name))

def octets : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, value => value.toUInt8 :: octets n (value / 256)

def number : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * number xs

def arrange (bigEndian : Bool) (xs : List UInt8) := if bigEndian then xs.reverse else xs

def copyBytes (bigEndian : Bool) (width count value : Nat) : Nat :=
  let stored := arrange bigEndian (octets width value)
  number (arrange bigEndian (stored.take count))

def Cast.apply (cast : Cast) (bigEndian : Bool) (p : Precision) (x : Raw p) : Raw p :=
  let source := x.toNat % 2 ^ cast.src.precision.width
  let dest := match cast.transfer with
    | .builtin => source
    | .memcpy len => copyBytes bigEndian (bytes cast.src.precision) len source
  BitVec.ofNat p.width (dest % 2 ^ cast.dst.precision.width)

end Vive.C.Floating.Header
