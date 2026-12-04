-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Fields
import ViveProofs.Ownership.Termination.Propagation.Fresh

/-!
# Taking a structural view of the current storage

A reader follows one shared reference when present.
It recovers the length and the individual abstract fields
of the allocation without depending on an owner identity.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

def focus : Fact → Fact | .group .reference fs => fs[0]! | p => p

def unwrap : Value → Value | .reference v => v | v => v

theorem Holds.focus (h : Holds f (some v)) : Holds (Propagation.focus f) (some (unwrap v)) := by
  cases h with
  | any => exact .any
  | live => exact .live
  | wordAny => exact .wordAny
  | word => exact .word
  | group sh len all =>
    cases v <;> try contradiction
    all_goals cases Option.some.inj sh
    case reference.refl => exact all 0
    all_goals exact .group rfl len all

def detail : Fact → Option (Form × Store) | .group k xs => some (k,xs) | _ => none

theorem Holds.describe (h : Holds f (some v)) (d : detail f = some (k,fs)) :
    ∃ xs, Propagation.members v = some (k,xs) ∧ Fits fs xs := by
  cases h <;> try contradiction
  cases Option.some.inj d
  rename_i sh len all
  exact ⟨_,sh,len,all⟩

def block (s : Store) (i : Nat) := detail (focus s[i]!)

theorem Fits.describe (h : Fits s t) (read : liveAt t i = .ok v) (d : block s i = some (k,fs)) :
    ∃ xs, members (unwrap v) = some (k,xs) ∧ Fits fs xs :=
  (h.read read).focus.describe d

theorem Fits.words (h : Fits s t) (k : block s i = some (.storage,fs)) (r : readWords t i = .ok data) :
    ∃ xs : Array UInt64, data = xs.toSubarray ∧ Fits fs (ofWords xs) := by
  obtain ⟨v,read,got⟩ := Result.bind_ok r
  obtain ⟨_,sh,fit⟩ := h.describe read k
  cases v <;> try contradiction
  case reference target =>
    cases target <;> try contradiction
    cases Option.some.inj sh
    exact ⟨_,(Except.ok.inj got).symm,fit⟩
  cases Option.some.inj sh
  exact ⟨_,(Except.ok.inj got).symm,fit⟩

theorem Fits.indexed (h : Fits s t) (k : block s i = some (.cells n,fs)) (r : readIndexed t i = .ok (num,cells)) :
    n = num ∧ Fits fs cells := by
  obtain ⟨v,read,got⟩ := Result.bind_ok r
  obtain ⟨_,sh,fit⟩ := h.describe read k
  cases v <;> try contradiction
  case reference target =>
    cases target <;> try contradiction
    cases Option.some.inj sh
    cases Except.ok.inj got
    exact ⟨rfl,fit⟩
  cases Option.some.inj sh
  cases Except.ok.inj got
  exact ⟨rfl,fit⟩

def Form.length (fs : Store) : Form → Option Nat
  | .bytes n | .cells n => some n
  | .buffer _ | .record | .storage => some fs.size
  | _ => none

theorem Fits.length (h : Fits s t) (k : block s i = some (kind,fs)) (len : kind.length fs = some n)
    (r : readLength t i = .ok amount) : amount = n := by
  obtain ⟨v,read,got⟩ := Result.bind_ok r
  obtain ⟨_,sh,fit⟩ := h.describe read k
  cases v <;> try contradiction
  case reference target =>
    cases target <;> try contradiction
    all_goals cases Option.some.inj sh; cases Except.ok.inj got; cases Option.some.inj len
    all_goals first | rfl | simpa [fields,ofWords] using fit.size.symm
  all_goals cases Option.some.inj sh; cases Except.ok.inj got; cases Option.some.inj len
  all_goals first | rfl | simpa [fields,ofWords] using fit.size.symm

def lengths : Reader
  | s,.len dst src => do
    let ⟨(kind,cells),info⟩ ← (block s src).attach
    let ⟨n,h⟩ ← (kind.length cells).attach
    return certain s _ true (s.set! dst (.word n.toUInt64)) (by
      intro _ _ _ _ fit raw
      obtain ⟨val,r,out⟩ := Result.bind_ok raw
      cases fit.length info h r
      cases Except.ok.inj out
      exact ⟨rfl,fit.set .word _⟩)
  | s,.scap dst src => do
    let ⟨(.cells _,fs),info⟩ ← (block s src).attach | none
    return certain s _ true (s.set! dst (.word fs.size.toUInt64)) (by
      intro _ _ _ _ fit raw
      obtain ⟨⟨n,vs⟩,r,out⟩ := Result.bind_ok raw
      have eq := (fit.indexed info r).2.size
      cases Except.ok.inj out
      rw [eq]
      exact ⟨rfl,fit.set .word _⟩)
  | s,.slen dst src => do
    let ⟨(.cells n,_),info⟩ ← (block s src).attach | none
    return certain s _ true (s.set! dst (.word n.toUInt64)) (by
      intro _ _ _ _ fit raw
      obtain ⟨⟨num,vs⟩,r,out⟩ := Result.bind_ok raw
      cases (fit.indexed info r).1
      cases Except.ok.inj out
      exact ⟨rfl,fit.set .word _⟩)
  | _,_ => none

end ViveProofs.Ownership.Termination.Propagation
