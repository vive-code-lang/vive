-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Guard
import ViveProofs.Renderer.Ordered.Trips
import ViveProofs.Renderer.Ordered.Span

/-! The preheader obtains the initial countdown as its lap count.
    A descending byte span checks the one-past cursor while an
    ascending span checks the requested end. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Scalar.Ordered
open Renderer.Ordered.Span
variable {j : Job} {low : UInt64}

private theorem seek (n : UInt64) : Trips.seek n 0 countdown = some n := by
  rw [Trips.seek]
  split
  · rename_i hz
    exact congrArg some hz.symm
  · rename_i nz
    have ne : n.toNat ≠ 0 := fun h => nz (UInt64.toNat_inj.mp h)
    have pos : 0 < n := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero ne)
    simp [countdown,Trips.delta,pos]

private theorem finish (n : UInt64) : Trips.finish n n countdown n = ⟨true,some n⟩ := by
  simp [Trips.finish,Trips.published,Trips.total,countdown,C.Scalar.Ordered.Runtime.room]

theorem counted (n : UInt64) : Trips.result n 0 countdown = ⟨true,some n⟩ := by
  have start : C.Scalar.Ordered.Runtime.shift? n countdown.negativePhase countdown.phase = some n := by simp [C.Scalar.Ordered.Runtime.shift?,countdown]
  rw [Trips.result,start]
  change Trips.complete n n countdown (Trips.seek n 0 countdown) = _
  rw [seek]
  exact finish n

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
  · have win (start) : (j.window j.laps start).accepts = true ↔ j.fits start :=
      windows _ _ _ _ (by omega)
    simp only [Job.test,counted,Bool.true_and,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,win]
    have len : 1 < j.laps := UInt64.lt_iff_toNat_lt.mpr long
    exact ⟨fun ⟨⟨⟨lo,x⟩,y⟩,_⟩ => ⟨lo,⟨x,y⟩,long⟩,fun ⟨lo,h,_⟩ => ⟨⟨⟨lo,h.src⟩,h.dst⟩,len⟩⟩
  · have small : ¬1 < j.laps := fun h => long (UInt64.lt_iff_toNat_lt.mp h)
    simp [Job.test,counted,small,long]

theorem helpers (trip : Trips.Checked header) (span : Span.Checked header) :
    j.require trip span low = some (j.test low) := by
  have count := Renderer.Ordered.Trips.evaluated (p := countdown) (start := j.laps) (limit := 0) trip (by decide)
  rw [counted] at count
  simp only [Job.require,count,Renderer.Ordered.Span.evaluated,Job.test,counted]
  by_cases short : j.laps < low <;> cases read : (j.window j.laps j.src).accepts <;> cases write : (j.window j.laps j.dst).accepts <;>
    simp [short,←UInt64.not_lt,read,write]

end ViveProofs.Renderer.Views.Relocate
