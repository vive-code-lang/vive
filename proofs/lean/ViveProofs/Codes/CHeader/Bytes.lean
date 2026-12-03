-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Compiler.ByteLiterals.Native.Octal

namespace ViveProofs.Codes.CHeader

open Compiler.ByteLiterals.Native (Octet octet? octet_iff)

def Printable (c : Char) := ' ' ≤ c ∧ c ≤ '~' ∧ c ≠ '"' ∧ c ≠ '?' ∧ c ≠ '\\'

instance (c : Char) : Decidable (Printable c) := by unfold Printable; infer_instance

/-- Contents of a C string argument before the storage terminator.
    A three-digit octal escape is self-delimiting even before a digit. -/
inductive Quoted : List Char → List UInt8 → List Char → Prop
  | endMark : Quoted ('"' :: rest) [] rest
  | plain (ascii : Printable c) (tail : Quoted src bytes rest) :
      Quoted (c :: src) (c.toNat.toUInt8 :: bytes) rest
  | escaped (value : Octet a b c byte) (tail : Quoted src bytes rest) :
      Quoted ('\\' :: a :: b :: c :: src) (byte :: bytes) rest

def quoted? : List Char → Option (List UInt8 × List Char)
  | '"' :: rest => some ([],rest)
  | '\\' :: a :: b :: c :: src => do
    let byte ← octet? a b c
    let (bytes,rest) ← quoted? src
    return (byte :: bytes,rest)
  | c :: src => do
    guard (Printable c)
    let (bytes,rest) ← quoted? src
    return (c.toNat.toUInt8 :: bytes,rest)
  | [] => none

private theorem Quoted.read (h : Quoted src bytes rest) : quoted? src = some (bytes,rest) := by
  induction h with
  | endMark => rfl
  | plain ascii _ ih =>
    rw [quoted?.eq_3 _ _ ascii.2.2.1 (by exact fun _ _ _ _ h _ => ascii.2.2.2.2 h)]
    simp [ascii,guard,ih]
  | escaped oct _ ih => simp [quoted?,octet_iff.mpr oct,ih]

private theorem of_quoted (ok : quoted? src = some (bytes,rest)) : Quoted src bytes rest := by
  unfold quoted? at ok
  split at ok
  · cases Option.some.inj ok
    exact .endMark
  · obtain ⟨c,oct,more⟩ := Option.bind_eq_some.mp ok
    obtain ⟨⟨bs,rs⟩,tail,eq⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj eq
    exact .escaped (octet_iff.mp oct) (of_quoted tail)
  · simp [guard,Option.bind_eq_some] at ok
    obtain ⟨plain,bs,tail,eq⟩ := ok
    cases eq
    exact .plain plain (of_quoted tail)
  · contradiction
termination_by src.length

theorem quoted_iff : quoted? src = some (bytes,rest) ↔ Quoted src bytes rest :=
  ⟨of_quoted,Quoted.read⟩

end ViveProofs.Codes.CHeader
