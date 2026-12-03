-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Subnormals

/-!
# Flushing a tiny arithmetic result

The output control observes the rounded magnitude with an unrestricted
exponent. A nonzero exact magnitude that is tiny after that rounding
is delivered as signed zero, raising both underflow and inexact.
The inputs and results can use distinct controls. The gradual setting
recovers the directed IEEE answer and flags.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Vive.IEEE.Ambient
open Floating (Exact operand)

def exactPart (mode : Mode) : Event → Option (Precision × Exact)
  | .fromInt p _ n => some (p,integer n)
  | .convert src dst x => some (dst,operand src x)
  | .binary p op x y => some (p,exactBinary mode op (operand p x) (operand p y))
  | .fma p x y z => some (p,exactFused mode (operand p x) (operand p y) (operand p z))
  | _ => none

def zeroed? (mode : Mode) (e : Event) : Option UInt64 := do
  let (p,.rational s n d t) ← exactPart mode e | none
  guard (tiny p .after (modeDirection mode s) n d t)
  return wordBits (zero p s)

def forced? (ctl : Subnormals) (mode : Mode) (e : Event) :=
  if ctl.zeroOutput then zeroed? mode (adjust ctl e) else none

def delivered (ctl : Subnormals) (mode : Mode) (e : Event) : UInt64 :=
  match forced? ctl mode e with
  | none => answer mode (adjust ctl e)
  | some zero_ => zero_

def Delivered (ctl : Subnormals) (mode : Mode) (e : Event) (v : UInt64) :=
  match forced? ctl mode e with
  | none => Answer mode (adjust ctl e) v
  | some zero_ => v = zero_

def conditions (policy : Profile) (ctl : Subnormals) (mode : Mode) (e : Event) :=
  let flags := raised policy mode (adjust ctl e)
  if (forced? ctl mode e).isSome then {flags with underflow := true, inexact := true} else flags

theorem exact_shape (h : exactPart mode e = some (p,num)) : e.output = .fp p ∧ num.valid := by
  cases e <;> cases h
  case fromInt => exact ⟨rfl,Nat.zero_lt_one⟩
  case convert => exact ⟨rfl,Floating.operand_valid ..⟩
  case binary => exact ⟨rfl,exactBinary_valid _ _ (Floating.operand_valid ..) (Floating.operand_valid ..)⟩
  case fma => exact ⟨rfl,exactFused_valid _ (Floating.operand_valid ..) (Floating.operand_valid ..) (Floating.operand_valid ..)⟩

def Flushed (mode : Mode) (e : Event) (w : UInt64) :=
  ∃ p s n d t, exactPart mode e = some (p,.rational s n d t) ∧
    Tiny p .after (modeDirection mode s) n d t ∧ w = wordBits (zero p s)

theorem zeroed_iff : zeroed? mode e = some w ↔ Flushed mode e w := by
  constructor
  · intro h
    obtain ⟨⟨p,num⟩,part,result⟩ := Option.bind_eq_some.mp h
    cases num <;> try contradiction
    rename_i s n d t
    have hd : 0 < d := (exact_shape part).2
    change ((guard (tiny p .after (modeDirection mode s) n d t = true) : Option Unit).bind (fun _ => some (wordBits (zero p s)))) =
      some w at result
    simp only [guard] at result
    split at result
    · exact ⟨p,s,n,d,t,part,(tiny_iff hd).mp (by assumption),(Option.some.inj result).symm⟩
    · contradiction
  · rintro ⟨p,s,n,d,t,part,small,rfl⟩
    have hd : 0 < d := (exact_shape part).2
    simp [zeroed?, part, (tiny_iff hd).mpr small, guard]

theorem forced_iff : forced? ctl mode e = some w ↔ ctl.zeroOutput ∧ Flushed mode (adjust ctl e) w := by
  unfold forced?
  split <;> simp_all [zeroed_iff]

theorem forced_shape (hit : forced? ctl mode e = some w) :
    ∃ p s, e.output = .fp p ∧ w = wordBits (zero p s) := by
  obtain ⟨_,p,s,_,_,_,exact,_,rfl⟩ := forced_iff.mp hit
  exact ⟨p,s,(adjust_output ..).symm.trans (exact_shape exact).1,rfl⟩

private theorem fp_carrier (h : e.output = .fp p) (fit : v.toNat < 2^p.width) : Event.returns e v := by
  cases e <;> cases h <;> exact fit

theorem Delivered.returns (h : Delivered ctl mode e v) : e.returns v := by
  unfold Delivered at h
  split at h
  · exact (adjust_returns ..).mp h.returns
  · subst v
    obtain ⟨p,s,port,rfl⟩ := forced_shape (by assumption)
    exact fp_carrier port (by rw [wordBits_nat]; exact (zero p s).isLt)

theorem delivered_valid (ctl : Subnormals) (mode : Mode) (e : Event) : Delivered ctl mode e (delivered ctl mode e) := by
  simp only [Delivered,delivered]
  split <;> first | rfl | exact canonical ..

theorem gradual (mode : Mode) (e : Event) : Delivered {} mode e x ↔ Answer mode e x := Iff.rfl

theorem gradual_flags (policy : Profile) (mode : Mode) (e : Event) :
    conditions policy {} mode e = raised policy mode e := rfl

private theorem exact_overflow (h : exactPart mode e = some (p,num)) :
    (raised policy mode e).overflow = (exactFlags p mode policy.detect num).overflow := by
  cases e <;> cases h <;> rfl

theorem flushed_status (hit : forced? ctl mode e = some v) :
    let f := conditions policy ctl mode e
    f.underflow ∧ f.inexact ∧ ¬ f.overflow := by
  simp only [conditions,hit,Option.isSome_some,↓reduceIte,true_and]
  obtain ⟨_,_,_,_,_,_,part,tiny,_⟩ := forced_iff.mp hit
  have hd := (exact_shape part).2
  rw [exact_overflow part,exactFlags,overflow_status hd]
  exact tiny_overflow hd tiny

theorem conditions_status (policy : Profile) (ctl : Subnormals) (mode : Mode) (e : Event) :
    NumericStatus (conditions policy ctl mode e) := by
  cases got : forced? ctl mode e with
  | none => simpa [conditions,got] using raised_status (adjust ctl e) mode policy
  | some v =>
    obtain ⟨_,loss,no⟩ := flushed_status (policy := policy) got
    exact ⟨fun _ => loss, fun _ => loss, fun over => (no over).elim⟩

end ViveProofs.Arithmetic.Ambient
