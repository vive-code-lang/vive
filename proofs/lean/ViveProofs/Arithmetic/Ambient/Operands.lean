-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Oracle

/-!
# Recovering the operands and result of a provider request

At a typed wire boundary, extracting the raw word after boxing
preserves every payload bit. Source slots and wire inputs are
mutual inverses at a complete input frame. The result carrier
has the width advertised by the operation, even when its precise
arithmetic result is supplied by the environment.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Vive.IEEE.Ambient
open Vive.Core.Reference.Ambient

theorem width_le (p : Precision) : p.width ≤ 64 := by cases p <;> decide

theorem wordBits_nat (x : Raw p) : (wordBits x).toNat = x.toNat := by
  simp only [wordBits, UInt64.toNat_ofBitVec, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (width_le p)))

theorem bits_word (x : Raw p) : bits p (wordBits x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp [bits, BitVec.toNat_setWidth, UInt64.toNat_toBitVec, wordBits_nat, Nat.mod_eq_of_lt x.isLt]

theorem word_bits (fit : x.toNat < 2^p.width) : wordBits (bits p x) = x := by
  apply UInt64.toNat_inj.mp
  simp [bits, wordBits_nat, BitVec.toNat_setWidth, UInt64.toNat_toBitVec, Nat.mod_eq_of_lt fit]

theorem unbox_box (fit : x.toNat < 2^port.width) : unbox port (box port x) = some x := by
  cases port with
  | word => rfl
  | fp p => simp [unbox, box, word_bits (p := p) fit]

theorem unbox_iff : unbox port v = some x ↔ x.toNat < 2^port.width ∧ v = box port x := by
  constructor
  · intro eq
    cases port <;> cases v <;> try contradiction
    case word.word x' =>
      cases Option.some.inj eq
      exact ⟨x.toNat_lt,rfl⟩
    case fp.fp p q y =>
      unfold unbox at eq
      by_cases same : q = p
      · cases same
        simp only [↓reduceIte, Option.some.injEq] at eq
        cases eq
        rw [wordBits_nat]
        exact ⟨y.isLt, by simp [box, bits_word]⟩
      · simp [same] at eq
  · rintro ⟨fit, rfl⟩
    exact unbox_box fit

theorem supplied_length (h : Supplied ps xs) : ps.length = xs.length := by
  induction ps generalizing xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons p ps ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => simp only [List.length_cons, ih h.2]

theorem inputs_iff : inputs ps vs = some xs ↔ Supplied ps xs ∧ vs = (ps.zipWith box xs).map some ++ [none] := by
  induction ps generalizing vs xs with
  | nil =>
    constructor
    · intro read
      unfold inputs at read
      split at read <;> first | contradiction | skip
      cases Option.some.inj read
      exact ⟨True.intro,rfl⟩
    · rintro ⟨h,rfl⟩
      cases xs <;> first | rfl | contradiction
  | cons p ps ih =>
    constructor
    · intro read
      cases vs with
      | nil => contradiction
      | cons v vs =>
        cases v with
        | none => contradiction
        | some v =>
          obtain ⟨w, enc, rest⟩ := Option.bind_eq_some.mp read
          obtain ⟨ws, cap, done⟩ := Option.bind_eq_some.mp rest
          cases Option.some.inj done
          obtain ⟨fit,rfl⟩ := unbox_iff.mp enc
          obtain ⟨ready,rfl⟩ := ih.mp cap
          exact ⟨⟨fit,ready⟩,rfl⟩
    · rintro ⟨ready,rfl⟩
      cases xs with
      | nil => contradiction
      | cons x xs =>
        have rest := ih.mpr ⟨ready.2,rfl⟩
        simp [inputs, unbox_box ready.1, rest]

theorem frame_iff (op : Instruction) :
    inputs op.inputs (slots : Vive.Core.Reference.Slots).toList = some xs ↔
      Supplied op.inputs xs ∧ slots = frame op xs none := by
  rw [inputs_iff]
  constructor
  · rintro ⟨ready,eq⟩
    exact ⟨ready,by simpa [frame] using congrArg List.toArray eq⟩
  · rintro ⟨ready,rfl⟩
    exact ⟨ready,by simp [frame]⟩

def FitsResult (p : Port) (out : Option UInt64) := ∀ x, out = some x → x.toNat < 2^p.width

theorem event_fit (h : e.returns v) : v.toNat < 2^(Event.output e).width := by
  cases e <;> first | exact v.toNat_lt | exact h

private theorem issue_port (h : op.prepare xs = some (.invoke e)) : Event.output e = Instruction.output op := by
  unfold Instruction.prepare Instruction.prepareWith at h
  split at h <;> try contradiction
  all_goals first | (cases h; rfl) | skip
  all_goals
    simp only [Checks.specified, Action.ofOption, Option.some.injEq] at h
    split at h <;> first | contradiction | cases h; rfl

theorem result_fit (h : op.Exec env xs before out after) : FitsResult (Instruction.output op) out := by
  rintro x rfl
  obtain ⟨_, _, prep, run⟩ := h
  cases run with
  | invoke call valid =>
    rw [← issue_port prep]
    exact event_fit valid

def returned (op : Instruction) (s : Vive.Core.Reference.Slots) :=
  s.toList.getLast?.join.bind (unbox op.output)

theorem returned_frame (bound : FitsResult op.output result) :
    returned op (frame op xs result) = result := by
  cases result with
  | none => simp [returned, frame]
  | some x => simp [returned, frame, unbox_box (bound x rfl)]

end ViveProofs.Arithmetic.Ambient
