-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Dyadic
import ViveProofs.Codes.CHeader.Magnitude

namespace ViveProofs.Codes.CHeader

open Vive.IEEE

def huge : Precision → List Char
  | .binary32 => "HUGE_VALF".toList
  | .binary64 => "HUGE_VAL".toList

def suffix : Precision → List Char
  | .binary32 => ['f']
  | .binary64 => []

private def unsuffix? (p : Precision) (src : List Char) : Option (List Char) :=
  match p with
  | .binary32 => match src.reverse with | 'f'::body => some body.reverse | _ => none
  | .binary64 => some src

private theorem unsuffix_iff : unsuffix? p src = some body ↔ src = body ++ suffix p := by
  cases p with
  | binary64 => simp [unsuffix?,suffix]
  | binary32 =>
    constructor
    · intro h
      simp only [unsuffix?] at h
      split at h
      · rename_i tail rev
        cases Option.some.inj h
        simpa [suffix] using congrArg List.reverse rev
      · contradiction
    · rintro rfl
      simp [suffix,unsuffix?]

def UnsignedFloat (p : Precision) (neg : Bool) (src : List Char) (x : Number) :=
  if src = huge p then Number.infinity neg = x else
    ∃ body n t, src = body ++ suffix p ∧ Dyadic body n t ∧ Number.finite neg n t = x

def Floating (p : Precision) (src : List Char) (x : Number) :=
  match src with
  | '-'::str => UnsignedFloat p true str x
  | _ => UnsignedFloat p false src x

private def bare? (p : Precision) (neg : Bool) (src : List Char) : Option Number :=
  if src = huge p then some (.infinity neg) else do
    let body ← unsuffix? p src
    let (n,t) ← dyadic? body
    return .finite neg n t

private theorem bare_iff : bare? p neg src = some x ↔ UnsignedFloat p neg src x := by
  unfold bare? UnsignedFloat
  split
  · simp
  · simp [Option.bind_eq_some,unsuffix_iff,dyadic_iff]

def floating? (p : Precision) (src : List Char) : Option Number :=
  match src with
  | '-'::str => bare? p true str
  | _ => bare? p false src

theorem floating_iff : floating? p src = some x ↔ Floating p src x := by
  unfold floating? Floating
  split <;> exact bare_iff

/-- A C numeric token with the correct precision denotes the exact
    signed dyadic value or infinity of the source bits. -/
def Exact (p : Precision) (src : List Char) (bits : Raw p) :=
  ∃ x, Floating p src x ∧ Represents x (decode p bits)

def exact? (p : Precision) (src : List Char) (bits : Raw p) :=
  (floating? p src).any (represents · (decode p bits))

theorem exact_iff : exact? p src bits ↔ Exact p src bits := by
  simp only [exact?,Exact,←floating_iff]
  cases floating? p src <;> simp [represents_iff]

theorem Exact.unique (a : Exact p src first) (b : Exact p src second) : first = second := by
  obtain ⟨x,left,f⟩ := a
  obtain ⟨y,right,g⟩ := b
  cases Option.some.inj ((floating_iff.mpr left).symm.trans (floating_iff.mpr right))
  exact f.bits.symm.trans g.bits

end ViveProofs.Codes.CHeader
