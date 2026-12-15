-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Integer
import ViveProofs.CoreSyntax.Delimiter

namespace ViveProofs.Codes.CHeader

def Split (sep : Char) (src a b : List Char) := src = a ++ sep :: b ∧ sep ∉ a ∧ sep ∉ b

open Vive.C.Hexadecimal (split?)

theorem split_iff : split? sep src = some (a,b) ↔ Split sep src a b := by
  constructor
  · intro h
    unfold split? at h
    split at h
    · contradiction
    · rename_i left c right parts
      split at h
      · contradiction
      · cases Option.some.inj h
        obtain ⟨chars, plain, stop⟩ := CoreSyntax.cut_iff.mp parts
        have : c = sep := by simpa using stop c _ rfl
        subst c
        exact ⟨chars, by intro bad; simpa using plain sep bad, by assumption⟩
  · rintro ⟨eq, left, right⟩
    have cut : CoreSyntax.Cut (· != sep) src a (sep::b) :=
      ⟨eq, fun c mem => bne_iff_ne.mpr (fun same => left (same ▸ mem)), by simp⟩
    simp [split?, cut.read, right]

def Exponent (src : List Char) (pow : Int) :=
  match src with
  | '+'::ds => ∃ n, Text.Natural (String.mk ds) n ∧ (n:Int) = pow
  | '-'::ds => ∃ n, Text.Natural (String.mk ds) n ∧ -(n:Int) = pow
  | _ => False

private def power? (src : List Char) : Option Int :=
  match src with
  | '+'::ds => (String.mk ds).toNat?.map Int.ofNat
  | '-'::ds => (String.mk ds).toNat?.map (fun n : Nat => -(n:Int))
  | _ => none

private theorem power_iff : power? src = some n ↔ Exponent src n := by
  unfold power? Exponent
  split <;> simp [Text.toNat_iff]

/-- Both sides of the radix point contribute hexadecimal digits. -/
def Coefficient (src : List Char) (n width : Nat) :=
  ∃ whole frac, Split '.' src whole frac ∧ whole ≠ [] ∧ frac ≠ [] ∧
    Digits (whole++frac) 0 n ∧ frac.length = width

private def coefficient? (src : List Char) : Option (Nat × Nat) := do
  let (whole,frac) ← split? '.' src
  guard (whole ≠ [] ∧ frac ≠ [])
  let m ← digits? (whole++frac) 0
  return (m,frac.length)

private theorem coefficient_iff : coefficient? src = some (n,w) ↔ Coefficient src n w := by
  simp [coefficient?,Coefficient,Option.bind_eq_some,guard,split_iff,digits_iff,
    and_comm, and_left_comm, and_assoc, exists_and_left]

/-- The C hexadecimal floating token denotes n × 2^scale, with one
    factor of 2^-4 per fractional hex digit. -/
def Dyadic (src : List Char) (n : Nat) (scale : Int) :=
  match src with
  | '0'::'x'::cs => ∃ base exp width power, Split 'p' cs base exp ∧
      Coefficient base n width ∧ Exponent exp power ∧ power - 4*(width:Int) = scale
  | _ => False

def dyadic? (src : List Char) : Option (Nat × Int) :=
  match src with
  | '0'::'x'::cs => do
    let (base,exp) ← split? 'p' cs
    let (n,width) ← coefficient? base
    let power ← power? exp
    return (n,power - 4*(width:Int))
  | _ => none

theorem dyadic_iff : dyadic? src = some (n,s) ↔ Dyadic src n s := by
  unfold dyadic? Dyadic
  split <;> simp [Option.bind_eq_some, split_iff, coefficient_iff, power_iff, and_assoc]
  simp [and_comm, and_left_comm, and_assoc, exists_and_left]

end ViveProofs.Codes.CHeader
