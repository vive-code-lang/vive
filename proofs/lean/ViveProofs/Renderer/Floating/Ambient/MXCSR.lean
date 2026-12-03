-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Profile
import ViveProofs.Exports.Floating.Control.Eligible

/-!
# The ambient IEEE state in an x86 MXCSR value

The four rounding modes occupy bits 13 and 14. Bit 6 controls
subnormal inputs and bit 15 controls tiny outputs. Bits 0, 2, 3, 4
and 5 report the five IEEE flags with corresponding masks seven bits
above. The additional denormal-operand status bit has its own mask.
It stays outside the five IEEE flags modeled here. The ordinary
strict gate requires this mask and the all-masked gradual nearest
profile, along with its separate x87 control-word condition.
-/

namespace ViveProofs.Renderer.Floating.Ambient.MXCSR

open Arithmetic.Ambient
open Exports.Floating.Control (field)
open Vive.C.Floating.Control (Registers expected)

def mode (r : Nat) : Mode :=
  if r = 0 then .nearest else if r = 1 then .downward else if r = 2 then .upward else .toZero

private theorem nearest_iff : mode n = .nearest ↔ n = 0 := by
  unfold mode
  split
  · simp_all
  · split <;> simp_all; split <;> simp_all

def bit (value index : Nat) : Bool := field value index 1 ≠ 0

def collect (get : Nat → Bool) : Flags := ⟨get 0,get 2,get 3,get 4,get 5⟩

def state (mxcsr : Nat) : State :=
  let hi := mxcsr / 64
  { mode := mode (field hi 7 2)
    subnormals := ⟨bit hi 0,bit hi 9⟩
    enabled := collect (fun i => !(bit hi (i+1)))
    sticky := collect (bit (mxcsr % 64)) }

def Standard (s : State) := s.mode = .nearest ∧ s.subnormals = {} ∧ s.enabled = {}

theorem ordinary_iff (x : Nat) : Exports.Floating.Control.MXCSR x ↔ Standard (state x) ∧ bit x 8 := by
  simp [Exports.Floating.Control.MXCSR, Standard, state, nearest_iff, collect, bit, field]
  omega

theorem gate_iff (r : Registers) : (expected .x86).test r ↔
    Standard (state r.mxcsr.toNat) ∧ bit r.mxcsr.toNat 8 ∧ Exports.Floating.Control.X87 r.cw.toNat := by
  simp only [Exports.Floating.Control.gate_iff, Exports.Floating.Control.Eligible, ordinary_iff, and_assoc]

def code (denormal : Bool) (f : Flags) :=
  f.invalid.toNat + 2*denormal.toNat + 4*f.divideZero.toNat + 8*f.overflow.toNat +
    16*f.underflow.toNat + 32*f.inexact.toNat

/-- Replace status bits only. The denormal status is supplied separately. -/
def write (mxcsr : Nat) (denormal : Bool) (f : Flags) := mxcsr / 64 * 64 + code denormal f

private theorem code_spec (denormal : Bool) (f : Flags) :
    code denormal f < 64 ∧ collect (bit (code denormal f)) = f ∧ bit (code denormal f) 1 = denormal := by
  obtain ⟨i,z,o,u,x⟩ := f
  cases denormal <;> cases i <;> cases z <;> cases o <;> cases u <;> cases x <;> decide

theorem state_write (mxcsr : Nat) (denormal : Bool) (f : Flags) :
    state (write mxcsr denormal f) = {state mxcsr with sticky := f} := by
  obtain ⟨small,decode,_⟩ := code_spec denormal f
  have hi : write mxcsr denormal f / 64 = mxcsr / 64 := by unfold write; omega
  have lo : write mxcsr denormal f % 64 = code denormal f := by unfold write; omega
  simp only [state,hi,lo,decode]

theorem fits (bound : x < 2^32) (d : Bool) (f : Flags) : write x d f < 2^32 := by
  have low := (code_spec d f).1
  unfold write
  omega

theorem raises (profile : Profile) (e : Vive.IEEE.Ambient.Event) (mxcsr : Nat) (denormal : Bool) :
    state (write mxcsr denormal (advance profile (state mxcsr) e).sticky) = advance profile (state mxcsr) e := by
  rw [state_write]
  rfl

theorem admitted (r : Registers) (h : (expected .x86).test r) :
    (state r.mxcsr.toNat).mode = .nearest ∧ (state r.mxcsr.toNat).subnormals = {} ∧
      (state r.mxcsr.toNat).enabled = {} := ((gate_iff r).mp h).1

theorem register_return (mx : UInt32) (denormal : Bool) (run :
    Vive.C.Floating.Ambient.Adapter.Run a (service policy) store (state mx.toNat) ok next after) :
    ∃ result : UInt32, result.toNat / 64 = mx.toNat / 64 ∧ state result.toNat = after ∧
      bit result.toNat 1 = denormal := by
  let n := write mx.toNat denormal after.sticky
  have eq : (UInt32.ofNat n).toNat = n := Nat.mod_eq_of_lt (fits mx.toNat_lt denormal after.sticky)
  obtain ⟨mode,ctl,on,_⟩ := controls run
  have same : {state mx.toNat with sticky := after.sticky} = after := by
    generalize state mx.toNat = before at mode ctl on ⊢
    cases before; cases after; cases mode; cases ctl; cases on; rfl
  obtain ⟨low,_,flag⟩ := code_spec denormal after.sticky
  refine ⟨UInt32.ofNat n,?_, ?_, ?_⟩
  · rw [eq]; unfold n write; omega
  · rw [eq,show n = write mx.toNat denormal after.sticky from rfl,state_write,same]
  · rw [eq,show bit n 1 = bit (code denormal after.sticky) 1 by
      apply Bool.eq_iff_iff.mpr
      simp [bit,field,n,write]
      omega]
    exact flag

theorem strict_answer {r : Registers} (h : (expected .x86).test r) :
    let st := state r.mxcsr.toNat
    Delivered st.subnormals st.mode e v ↔ Answer .nearest e v := by
  obtain ⟨m,c,_⟩ := admitted r h
  simp only [m,c,gradual]

end ViveProofs.Renderer.Floating.Ambient.MXCSR
