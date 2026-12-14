-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Integer

namespace ViveProofs.Codes.CHeader

def Split (sep : Char) (src a b : List Char) := src = a ++ sep :: b ∧ sep ∉ a ∧ sep ∉ b

open Vive.C.Hexadecimal (split?)

private theorem span (pred : Char → Bool) (src acc : List Char) :
    List.span.loop pred src acc = (acc.reverse ++ src.takeWhile pred, src.dropWhile pred) := by
  induction src generalizing acc with
  | nil => simp [List.span.loop]
  | cons x xs ih => cases e : pred x <;> simp [List.span.loop, e, ih]

theorem split_iff : split? sep src = some (a,b) ↔ Split sep src a b := by
  simp only [split?, List.span, span, List.reverse_nil, List.nil_append]
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i c right parts
      obtain ⟨rfl, tail⟩ := Prod.mk.inj parts
      split at h
      · contradiction
      · cases Option.some.inj h
        have ender := List.head_dropWhile_not (· != sep) (l := src) (by simp [tail])
        have plain := List.all_eq_true.mp (List.all_takeWhile (l := src) (p := (· != sep)))
        simp [tail] at ender
        subst c
        exact ⟨by rw [← tail, List.takeWhile_append_dropWhile],
          by intro bad; simpa using plain sep bad, by assumption⟩
  · rintro ⟨rfl,left,right⟩
    have plain : ∀ c ∈ a, c != sep := fun c mem => bne_iff_ne.mpr (fun eq => left (eq ▸ mem))
    simp [List.dropWhile_append_of_pos plain, List.takeWhile_append_of_pos plain, right]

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
