-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Guard
import ViveProofs.Renderer.Ordered.Span

/-! The preheader obtains the initial countdown as its lap count.
    A descending byte span checks the one-past cursor while an
    ascending span checks the requested end. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Scalar.Ordered
open Renderer.Ordered.Span
variable {j : Job} {low : UInt64}

theorem windows (down : Bool) (len n w : UInt64) (positive : 0 < n.toNat) :
    (C.Views.Relocate.window down n len w).accepts = true ↔
      (if down then n.toNat ≤ w.toNat ∧ w.toNat ≤ len.toNat else w.toNat+n.toNat ≤ len.toNat) := by
  have nz : n ≠ 0 := fun e => by cases e; contradiction
  cases down
  · simp [C.Views.Relocate.window,bytes,nz]
  let a := C.Views.Relocate.window true n len w
  have top := w.toNat_lt
  have init : address a = (w.toNat : Int) - 1 := by simp [a,C.Views.Relocate.window,address,Renderer.Ordered.Runtime.signed]; omega
  have rep : representable a := by simp [a,C.Views.Relocate.window,representable,top]
  change a.accepts = true ↔ n.toNat ≤ w.toNat ∧ w.toNat ≤ len.toNat
  have empty : (a.count == 0) = false := by simp [a,C.Views.Relocate.window,nz]
  rw [Span.Arguments.accepts,empty,Bool.false_or]
  by_cases z : w.toNat = 0
  · cases eq : a.source
    · simp; omega
    · have got := (source_exact ..).mp eq
      rw [init] at got
      omega
  · let i := (w.toNat-1).toUInt64
    have iv : i.toNat = w.toNat-1 := UInt64.toNat_ofNat_of_lt' (show w.toNat-1 < 2^64 by omega)
    have src : a.source = some i := (source_exact ..).mpr ⟨rep,by rw [iv,init]; omega⟩
    have pos : 0 < a.count.toNat := positive
    rw [src,Option.any_some,admitted pos]
    simp only [bound,Renderer.Ordered.Span.distance,room,iv]
    simp [a,C.Views.Relocate.window]
    omega

theorem takes : j.test low = true ↔ low ≤ j.laps ∧ Room j ∧ 1 < j.laps.toNat := by
  by_cases long : 1 < j.laps.toNat
  · have win (start) : (j.window start).accepts = true ↔ j.fits start :=
      windows _ _ _ _ (by omega)
    simp only [Job.test,Bool.and_eq_true,decide_eq_true_eq,win]
    have len : 1 < j.laps := UInt64.lt_iff_toNat_lt.mpr long
    exact ⟨fun ⟨⟨⟨lo,x⟩,y⟩,_⟩ => ⟨lo,⟨x,y⟩,long⟩,fun ⟨lo,h,_⟩ => ⟨⟨⟨lo,h.src⟩,h.dst⟩,len⟩⟩
  · have small : ¬1 < j.laps := fun h => long (UInt64.lt_iff_toNat_lt.mp h)
    simp [Job.test,small,long]

theorem helpers (span : Span.Checked header) : j.require span low = some (j.test low) := by
  simp only [Job.require,Renderer.Ordered.Span.evaluated,Job.test]
  by_cases empty : j.laps = 0
  · simp [empty]
  by_cases short : j.laps < low <;> cases read : (j.window j.src).accepts <;> cases write : (j.window j.dst).accepts <;>
    simp [empty,short,←UInt64.not_lt,read,write]

end ViveProofs.Renderer.Views.Relocate
