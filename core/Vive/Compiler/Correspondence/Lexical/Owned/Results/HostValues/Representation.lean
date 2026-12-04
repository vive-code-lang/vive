-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues.Declarations
import Vive.Core.Reference.Typing.Arguments

/-!
# Nested host projections under ordinary physical typing

The representation of each field and slice element follows
from the corresponding declared product or element type.
The resulting profile treats a physical Boolean as a word.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues

open Core.Reference (Value Slots)

open Core.Reference.FrameOccupancy.Composition (layout Layout Shaped)

def physicalTable (rs : List Core.Record) := inventory rs (raw rs)

private def productInfo (rs : List Core.Record) (l : Layout) (v : Value) :=
  ∀ ts, l = .product ts → ∃ vs, v = .record vs ∧ TypedColumns (physicalTable rs) (ts.map (raw rs)) vs

private theorem fromFields {ts : List Core.Ty} {vs : List Value} (len : ts.length = vs.length)
    (all : ∀ t v, (t,v) ∈ ts.zip vs → Holds c (raw rs t) v) : TypedColumns c (ts.map (raw rs)) vs := by
  induction ts generalizing vs with
  | nil => cases vs <;> simp_all [TypedColumns]
  | cons t rest ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      have col := all t v (.head _)
      have rest := ih (Nat.succ.inj len) (fun t v h => all t v (.tail _ h))
      exact TypedColumns.cons col rest

private theorem reference (prod : productInfo rs (layout rs t) v) :
    Holds (physicalTable rs) (physical (.reference t)) (.reference v) := by
  cases t <;> try exact .unknown
  rename_i n args
  cases args <;> try exact .unknown
  cases hit : columns (physicalTable rs) n
  · exact .unlisted hit
  · obtain ⟨_,_,known,rfl⟩ := entry hit
    obtain ⟨vs,rfl,h⟩ := prod _ known
    exact TypedColumns.row hit h

private theorem slice {values : Array Value} (bounds : lo ≤ hi ∧ hi ≤ values.size)
    (items : ∀ v ∈ values, Holds c (raw rs t) v) :
    Holds c (physical (.slice t)) (.slice values lo hi) := by
  cases t <;> try exact .unknown
  rename_i h
  cases h <;> first | exact .slice bounds items | exact .unknown

private theorem both (h : Shaped rs l v) : Holds (physicalTable rs) (physical l) v ∧ productInfo rs l v := by
  induction h
  case product size _ ih =>
    refine ⟨.unknown,?_⟩
    intro ts eq
    cases eq
    exact ⟨_,rfl,fromFields size (fun t v h => (ih t v h).1)⟩
  case reference _ ih => exact ⟨reference ih.2,fun _ h => by cases h⟩
  case slice _ bounds ih => exact ⟨slice bounds (fun v h => (ih v h).1),fun _ h => by cases h⟩
  case word => exact ⟨.word,fun _ h => by cases h⟩
  case text => exact ⟨.text,fun _ h => by cases h⟩
  all_goals exact ⟨.unknown,fun _ h => by cases h⟩

theorem declared (h : Shaped rs (layout rs ty) v) : Holds (physicalTable rs) (raw rs ty) v := (both h).1

def representation (rs : List Core.Record) := profile (physicalTable rs) (raw rs)

theorem supported {visible : Nat → Bool} {s out : Slots}
    (args : Core.Reference.Typed.Parameters rs root live s) (public_ : ∀ i : Nat, visible i → out[i]! = s[i]!) :
    Agrees (representation rs root.args live visible) θ out := by
  apply profile_ok
  intro i a at_ held show_
  obtain ⟨v,h,valid⟩ := (args i a at_).get held
  exact ⟨_,(public_ i show_).trans h,declared valid⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues
