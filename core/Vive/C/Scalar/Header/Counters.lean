-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Selection

/-! Read the three active zero-count helper definitions from the same
    supplied header, including the loop and its ordered mutations. -/
namespace Vive.C.Scalar.Header.Counters
open Selection (load Either)

def word := load "word"
def count := load "count"
def int (n : Nat) := Expr.literal .int n
def endBit : BitEnd → Expr
  | .high => .binary .shl (.literal .u64 1) (int 63)
  | .low => int 1

def test (s : BitEnd) := Expr.unary .logicalNot (.binary .band word (endBit s))

def updates (s : BitEnd) : List (String × Expr) :=
  [("word",.binary (if s = .high then .shl else .shr) word (int 1)),
   ("count",.binary .add count (int 1))]

def portable (s : BitEnd) : Body :=
  .bind "count" .u64 (int 0) (.loop (test s) (updates s) (.done count))

def padding := Expr.binary .sub (.binary .mul (.literal .u64 8) (int 8)) (int 64)

def native (s : BitEnd) : Body :=
  let value := Expr.builtinCount (.full s) word
  .done (if s = .high then .binary .sub value padding else value)

def wide (s : BitEnd) (builtin : Bool) : Function :=
  ⟨[("word",.word)], .branch (.unary .logicalNot word) (.done (int 64)) (if builtin then native s else portable s)⟩

def fast32 := Expr.binary .add (int 32) (.cond word (.builtinCount .from32 word) (int 32))

def narrow (builtin : Bool) : Function :=
  ⟨[("word",.u32)],.done (if builtin then fast32 else .wordCount (.full .high) word)⟩

/-- Outcomes of the two directives selecting the long long and unsigned int intrinsics. -/
structure Profile where
  wide : Bool
  narrow : Bool
  deriving Repr

def Profile.condition (p : Profile) : String → Option Bool
  | "#if !defined(VV_PORTABLE_BITCOUNT) && (defined(__GNUC__) || defined(__clang__))" => some p.wide
  | "#if !defined(VV_PORTABLE_BITCOUNT) && (defined(__GNUC__) || defined(__clang__)) && UINT_MAX == UINT32_MAX" => some p.narrow
  | _ => none

structure Library where
  high : Function
  low : Function
  short : Function

def read (p : Profile) (text : String) : Option Library := do
  let fn := readIf p.condition text
  return ⟨← fn "vv_clz64", ← fn "vv_ctz64", ← fn "vv_clz64_from32"⟩

abbrev Accepted (lib : Library) :=
  Either (wide .high) lib.high ∧ Either (wide .low) lib.low ∧ Either narrow lib.short

structure Checked (p : Profile) (header : String) where
  library : Library
  parsed : read p header = some library
  accepted : Accepted library

def inspect (p : Profile) (header : String) : Option (Checked p header) :=
  match h : read p header with
  | none => none
  | some lib => if ok : Accepted lib then some ⟨lib,h,ok⟩ else none

def Library.full (lib : Library) : BitEnd → Function
  | .high => lib.high
  | .low => lib.low

def Library.bindWide (lib : Library) (helpers : Helpers) (fuel : Nat) : Helpers :=
  {helpers with count := fun fn x => match fn with
    | .full s => (lib.full s).apply helpers [x] fuel
    | .from32 => none}

/-- The fallback short function calls the wide function in this library. -/
def Library.link (lib : Library) (helpers : Helpers) (fuel : Nat) : Helpers :=
  let h := lib.bindWide helpers fuel
  {helpers with count := fun fn x => match fn with
    | .full s => h.count (.full s) x
    | .from32 => lib.short.apply h [x] fuel}

end Vive.C.Scalar.Header.Counters
