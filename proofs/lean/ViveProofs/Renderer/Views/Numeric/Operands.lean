-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Numeric
import ViveProofs.Renderer.Views.Group.Expressions
import ViveProofs.Renderer.Floating.Storage

/-!
Recover IEEE operands from the declared bit carriers of a byte worker and relate a numerical result to its stored word.
-/

namespace ViveProofs.Renderer.Views.Numeric

open Vive Core Reference Native
open IEEE (Precision Raw)
open Vive.C.Views (Vars)
open Vive.C.Floating (Fragment)
open ViewC.Group (homes)
open ViewC.Numeric (inputType outputType carrier refusal)
open Arithmetic.Floating (WordAt FloatAt)
variable {vars : Vars} {m : Memory} {s : Slots} {c : Vive.C.Views.Slots} {p : Precision} {i : Nat}
  {locs : Locations}

private theorem raw64 (x : Raw p) : x.toNat < 2^64 := by
  cases p with
  | binary64 => exact x.isLt
  | binary32 =>
    have h : x.toNat < 2^32 := x.isLt
    omega

private theorem word (state : Storage n m s c locs) [Named locs vars] (live : WordAt s arg u)
    (supplied : ∀ i, arg = .reg i → ((homes vars).place i).isSome) :
    Renderer.Floating.wordAt (homes vars) (Vive.C.Views.lookup vars c) arg u := by
  have some_ : ((homes vars).arg arg).isSome := by
    cases arg with
    | lit => rfl
    | reg i =>
      obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp (supplied i rfl)
      simp [ScalarC.Homes.arg,h]
  obtain ⟨e,hit⟩ := Option.isSome_iff_exists.mp some_
  exact ⟨e,hit,state.arg ((Arithmetic.Floating.read_word_iff ..).mpr live) (Group.operandSource hit)⟩

private theorem integer (state : Storage n m s c locs) [Named locs vars]
    (live : Arithmetic.Floating.IntegerAt s arg u)
    (supplied : ∀ i, arg = .reg i → ((homes vars).place i).isSome) :
    Renderer.Floating.integerAt (homes vars) (Vive.C.Views.lookup vars c) arg u := by
  cases arg with
  | lit => exact Renderer.Floating.integer_literal live
  | reg i =>
    obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp (supplied i rfl)
    have key : Vive.C.Views.number? vars x = some i := eq_of_beq (Option.filter_eq_some.mp hit).2
    have target : Vive.C.Views.readWord c i = some u := by
      obtain ⟨v,got,raw⟩ := Renderer.Workers.raw_read live
      obtain ⟨_,slot,held⟩ := state.has got (Named.named i (Vive.C.Views.named_number key))
      cases held <;> cases raw
      simp [Vive.C.Views.readWord,slot]
    exact ⟨_,_,_,by simp [FloatingC.integerArg,FloatingC.load,hit],numberCell key target,intWord_nat u⟩

private theorem raw (state : Storage n m s c locs) (live : FloatAt s p i bits)
    (present_ : ((homes vars).place i).isSome) (kind : Vive.C.Floating.carrier p = carrier vars i) :
    Renderer.Floating.rawAt (homes vars) (Vive.C.Views.lookup vars c) p i bits := by
  obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp present_
  have key : Vive.C.Views.number? vars x = some i := eq_of_beq (Option.filter_eq_some.mp hit).2
  have slot := state.atFP live
  have target : Vive.C.Views.readWord c i = some bits.toNat.toUInt64 := by simp [Vive.C.Views.readWord,slot]
  have value := numberCell key target
  refine ⟨.load (.outer x), by simp [FloatingC.load,hit], ?_⟩
  rw [kind]
  simpa [carrier,UInt64.toNat_ofNat,Nat.mod_eq_of_lt (raw64 bits)] using value

theorem inputs (state : Storage n m s c locs) [Named locs vars] (source : Arithmetic.Floating.Inputs s op pred)
    (typed : ViewC.Numeric.named vars op) :
    Renderer.Floating.Inputs (homes vars) (Vive.C.Views.lookup vars c) op pred := by
  cases source <;> constructor
  all_goals first
    | first | apply word state (by assumption) | apply integer state (by assumption)
      rintro k rfl
      exact (typed k List.mem_cons_self).1
    | apply raw state (by assumption)
      · exact (typed _ (by simp [ScalarOp.inputs])).1
      · exact beq_iff_eq.mp (typed _ (by simp [ScalarOp.inputs])).2

theorem stored {v : Reference.Value} {x : Vive.C.Scalar.Number}
    (ty : FloatingC.resultType op = some t) (repr_ : Renderer.Floating.representation v = some ⟨t,x.val⟩) :
    Holds m v (.word (Vive.C.Views.toWord x)) ∧ (Vive.C.Views.toWord x).toNat = x.val.toNat := by
  cases v <;> try contradiction
  case octet =>
    have same : Vive.C.Scalar.CType.fixed IntDomain.octet.rep = t :=
      congrArg Vive.C.Scalar.Number.ty (Option.some.inj repr_)
    have wide (p : Precision) : Vive.C.Floating.carrier p ≠ .fixed IntDomain.octet.rep := by cases p <;> decide
    rw [←same] at ty
    cases op <;> first
      | contradiction
      | exact (wide _ (Option.some.inj ty)).elim
      | exact (wide .binary64 (Option.some.inj ty)).elim
  case word w =>
    have val : (w.toNat : Int) = x.val := congrArg Vive.C.Scalar.Number.val (Option.some.inj repr_)
    simp only [Vive.C.Views.toWord, ← val,Workers.word_cast,Int.toNat_ofNat,UInt64.ofNat_toNat]
    exact ⟨.word,True.intro⟩
  case fp p bits =>
    have val : (bits.toNat : Int) = x.val := congrArg Vive.C.Scalar.Number.val (Option.some.inj repr_)
    have fits : Vive.C.Scalar.CType.u64.Fits bits.toNat := Renderer.Floating.fits_carrier .binary64 (raw64 bits)
    simp only [Vive.C.Views.toWord, ← val,convert_id fits,Int.toNat_ofNat]
    exact ⟨.fp,Nat.mod_eq_of_lt (raw64 bits)⟩

theorem bounded (source : Arithmetic.Floating.Inputs s op pred) (ref : pred.permitted (some v))
    (ty : FloatingC.resultType op = some t) (repr_ : Renderer.Floating.representation v = some ⟨t,value⟩)
    (small : outputType op = some .u32) : value.toNat < 2^32 := by
  have narrow (eq : t = .u32) : value.toNat < 2^32 := by
    have h := Renderer.Floating.representation_fits repr_
    rw [eq] at h
    change 0 ≤ value ∧ value ≤ 4294967295 at h
    omega
  cases source <;> try exact narrow (Option.some.inj (ty.symm.trans small))
  case bits p i bits hit =>
    cases p with
    | binary64 => simp [outputType,Vive.C.Floating.carrier,Vive.C.Scalar.CType.u32,Vive.C.Scalar.CType.u64] at small
    | binary32 =>
      cases Option.some.inj ref
      have eq : (bits.toNat.toUInt64.toNat : Int) = value := congrArg Vive.C.Scalar.Number.val (Option.some.inj repr_)
      rw [←eq]
      change bits.toNat % 2^64 < 2^32
      exact Nat.lt_of_le_of_lt (Nat.mod_le ..) bits.isLt

theorem result (source : Arithmetic.Floating.Inputs s op pred) : ∃ t, FloatingC.resultType op = some t := by
  cases source <;> exact ⟨_,rfl⟩

end ViveProofs.Renderer.Views.Numeric
