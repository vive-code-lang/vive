-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Octal.Literal

/-! Interpreting the octal escapes of the generated C literal. Every
    escape occupies a backslash and exactly three octal digits. -/
namespace Vive.C.Octal

private def digit (c : Char) (limit : Nat) := 48 ≤ c.toNat ∧ c.toNat < 48 + limit

private instance (c : Char) (limit : Nat) : Decidable (digit c limit) := by unfold digit; infer_instance

private def magnitude (a b c : Char) :=
  (a.toNat - 48) * 64 + (b.toNat - 48) * 8 + (c.toNat - 48)

/-- The three octal digits denote one representable unsigned byte. -/
def Octet (a b c : Char) (byte : UInt8) :=
  digit a 4 ∧ digit b 8 ∧ digit c 8 ∧ magnitude a b c = byte.toNat

def octet? (a b c : Char) : Option UInt8 :=
  if digit a 4 ∧ digit b 8 ∧ digit c 8 then some (magnitude a b c).toUInt8 else none

theorem octet_iff : octet? a b c = some byte ↔ Octet a b c byte := by
  unfold octet? Octet
  split
  · rename_i bounds
    have value : (magnitude a b c).toUInt8.toNat = magnitude a b c := by
      rw [Nat.toUInt8,UInt8.toNat_ofNat']
      unfold digit at bounds
      unfold magnitude
      omega
    simp only [Option.some.injEq, ←UInt8.toNat_inj, value, bounds.1, bounds.2.1, bounds.2.2, true_and]
  · rename_i bad
    exact ⟨by intro h; contradiction, fun x => (bad ⟨x.1,x.2.1,x.2.2.1⟩).elim⟩

/-- A complete C string body made entirely of fixed-width octal
    escapes. The suffix begins immediately after the closing quote. -/
inductive Body : List Char → List UInt8 → List Char → Prop
  | endMark : Body ('"' :: rest) [] rest
  | more (value : Octet a b c byte) (tail : Body src bytes rest) :
      Body ('\\' :: a :: b :: c :: src) (byte :: bytes) rest

def readBody : List Char → Option (List UInt8 × List Char)
  | '"' :: rest => some ([],rest)
  | '\\' :: a :: b :: c :: src => do
    let byte ← octet? a b c
    let (bytes,rest) ← readBody src
    return (byte :: bytes,rest)
  | _ => none

private theorem Body.read (h : Body src bytes rest) : readBody src = some (bytes,rest) := by
  induction h with
  | endMark => rfl
  | more value _ ih => simp [readBody,octet_iff.mpr value,ih]

private theorem of_read (ok : readBody src = some (bytes,rest)) : Body src bytes rest := by
  unfold readBody at ok
  split at ok
  · cases Option.some.inj ok; exact .endMark
  · obtain ⟨byte,digit,tail⟩ := Option.bind_eq_some.mp ok
    obtain ⟨⟨remaining,after⟩,more,eq⟩ := Option.bind_eq_some.mp tail
    cases Option.some.inj eq
    exact .more (octet_iff.mp digit) (of_read more)
  · contradiction
termination_by src.length

theorem readBody_iff : readBody src = some (bytes,rest) ↔ Body src bytes rest := ⟨of_read,Body.read⟩

def escape (b : UInt8) := (push "" b).data

private theorem value (n : UInt8) : (push.oct n).toNat = 48 + n.toNat % 8 := by
  change ((48 : UInt8) + n % 8).toNat = _
  simp [UInt8.toNat_add,UInt8.toNat_mod]
  omega

private theorem octet (n : UInt8) : Octet (push.oct (n/64)) (push.oct (n/8)) (push.oct n) n := by
  have bound := n.toNat_lt
  simp [Octet,digit,magnitude,value,UInt8.toNat_div]
  omega

theorem no_newline (b : UInt8) : '\n' ∉ escape b := by
  have digits (n : UInt8) : '\n' ≠ push.oct n := by
    intro eq
    have same : 10 = (push.oct n).toNat := congrArg Char.toNat eq
    rw [value] at same
    omega
  simp [escape,push,digits]

theorem written (bytes : List UInt8) : Body (bytes.flatMap escape ++ '"' :: rest) bytes rest := by
  induction bytes with
  | nil => exact .endMark
  | cons b _ ih => exact .more (octet b) ih

private theorem push_eq (s : String) (b : UInt8) :
    (push s b).data = s.data ++ escape b := by
  simp [push, escape, List.append_assoc]

private theorem fold (bytes : List UInt8) (s : String) :
    (bytes.foldl push s).data = s.data ++ bytes.flatMap escape := by
  induction bytes generalizing s with
  | nil => simp
  | cons b bs ih => rw [List.foldl_cons, ih, push_eq, List.flatMap_cons, List.append_assoc]

theorem literal_eq (data : Array UInt8) :
    literal data = "\"" ++ String.mk (data.toList.flatMap escape) ++ "\"" := by
  apply String.ext
  rw [literal, String.data_push, ← Array.foldl_toList, fold]
  rfl

end Vive.C.Octal
