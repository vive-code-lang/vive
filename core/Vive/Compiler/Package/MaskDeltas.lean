-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std
import Lean.Data.Json.FromToJson

namespace Vive.Compiler.Package.MaskDeltas

/-- A mask change lists the nonzero 64-bit words of its XOR with the previous mask. -/
abbrev Change := List (Nat × Nat)

private def split (n : Nat) : Change :=
  if h : n = 0 then [] else
    let i := n.log2 / 64
    let base := 2 ^ (i * 64)
    (i, n / base) :: split (n % base)
termination_by n
decreasing_by
  exact Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.two_pow_pos _))
    ((Nat.le_log2 h).mp (Nat.div_mul_le_self _ _))

private def join (words : Change) : Nat :=
  words.foldr (fun (i, w) rest => rest + 2 ^ (i * 64) * w) 0

private theorem join_split (n : Nat) : join (split n) = n := by
  fun_induction split n with
  | case1 => rw [split, dif_pos rfl]; rfl
  | case2 n h i base ih =>
    rw [split, dif_neg h]
    change join (split (n % base)) + base * (n / base) = n
    rw [ih, Nat.mod_add_div]

private def delta (prev next : Nat) := split (prev ^^^ next)

def encode (xs : Array Nat) : Array Change :=
  let masks := xs.toList
  ((0 :: masks).zipWith delta masks).toArray

private def advance (state : Nat × Array Nat) (words : Change) :=
  let next := state.1 ^^^ join words
  (next, state.2.push next)

def decode (xs : Array Change) : Array Nat := (xs.foldl advance (0, #[])).2

private theorem roundtrip (xs : List Nat) (prev : Nat) (out : Array Nat) :
    (((prev :: xs).zipWith delta xs).foldl advance (prev, out)).2.toList = out.toList ++ xs := by
  induction xs generalizing prev out with
  | nil => simp
  | cons x xs ih =>
    have step : advance (prev, out) (delta prev x) = (x, out.push x) := by
      simp [advance, delta, join_split, ← Nat.xor_assoc]
    simp [step, ih, List.append_assoc]

theorem decode_encode (xs : Array Nat) : decode (encode xs) = xs := by
  apply Array.ext'
  simp [decode, encode, List.foldl_toArray, roundtrip]

end Vive.Compiler.Package.MaskDeltas

namespace Vive.Compiler.Package
open Lean

/-- Frame facts remain ordinary masks in memory. Store a word per site for
    small frames and only the changed words for wide frames. -/
def FrameMasks := Array Nat
  deriving Inhabited

instance : ToJson FrameMasks where
  toJson masks :=
    let rows : Array Nat := masks
    if rows.all (· < UInt64.size) then toJson rows
    else Json.mkObj [("xor64", toJson (MaskDeltas.encode rows))]

instance : FromJson FrameMasks where
  fromJson?
    | .arr xs => fromJson? (α := Array Nat) (.arr xs)
    | j => MaskDeltas.decode <$> j.getObjValAs? (Array MaskDeltas.Change) "xor64"

end Vive.Compiler.Package
