-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Bytes
import ViveProofs.Codes.CHeader.Floating
import ViveProofs.Text.Fields

namespace ViveProofs.Codes.CHeader

open Vive.IEEE
open Text.Fields (strip strip_iff)

inductive Argument where
  | name (s : String)
  | number (n : Nat)
  | bytes (xs : List UInt8)
  | floating (p : Precision) (bits : Raw p)
  deriving Repr

def Scalar : Argument → List Char → Prop
  | .name s,chars => s.toList = chars
  | .number n,chars => Integer chars n
  | .floating p bits,chars => Exact p chars bits
  | .bytes _,_ => False

private def scalar : Argument → List Char → Bool
  | .name s,chars => s.toList == chars
  | .number n,chars => integer? chars == some n
  | .floating p bits,chars => exact? p chars bits
  | .bytes _,_ => false

private theorem scalar_iff : scalar a chars ↔ Scalar a chars := by
  cases a <;> simp [scalar,Scalar,integer_iff,exact_iff]

def interior (c : Char) := c != ',' && c != ')'

/-- A quoted string consumes its closing quote. Other arguments end
    at a comma or a right parenthesis. -/
def Token (a : Argument) (src rest : List Char) :=
  match a,src with
  | .bytes xs,'"' :: tail => Quoted tail xs rest
  | _,_ => Scalar a (src.takeWhile interior) ∧ src.dropWhile interior = rest

def consume (a : Argument) (src : List Char) : Option (List Char) :=
  match a,src with
  | .bytes xs,'"' :: tail => do
    let (got,rest) ← quoted? tail
    guard (got = xs)
    return rest
  | _,_ =>
    if scalar a (src.takeWhile interior) then some (src.dropWhile interior) else none

theorem consume_iff : consume a src = some rest ↔ Token a src rest := by
  unfold consume Token
  split
  · simp [Option.bind_eq_some,guard,quoted_iff]
  · simp [scalar_iff]

def separator (xs : List Argument) := if xs.isEmpty then [')'] else [',',' ']

/-- An invocation contains the ordered arguments and closes immediately
    after the final one. The suffix holds the line continuation, if any. -/
inductive Arguments : List Argument → List Char → List Char → Prop
  | done : Arguments [] rest rest
  | more (first : Token x src (separator xs ++ after)) (tail : Arguments xs after rest) :
      Arguments (x::xs) src rest

def arguments? : List Argument → List Char → Option (List Char)
  | [],src => some src
  | x::xs,src => do
    let rest ← consume x src
    let after ← strip (separator xs) rest
    arguments? xs after

theorem arguments_iff : arguments? xs src = some rest ↔ Arguments xs src rest := by
  induction xs generalizing src with
  | nil =>
    simp only [arguments?,Option.some.injEq]
    exact ⟨fun h => h ▸ .done, fun h => by cases h; rfl⟩
  | cons x xs ih =>
    simp only [arguments?,bind,Option.bind_eq_some,consume_iff,strip_iff,ih]
    constructor
    · rintro ⟨_,tok,_,rfl,tail⟩
      exact .more tok tail
    · intro h
      cases h with | more tok tail => exact ⟨_,tok,_,rfl,tail⟩

end ViveProofs.Codes.CHeader
