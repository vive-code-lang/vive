-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Refinements

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

abbrev Words := Nat → Option UInt64
def Fits (r : WordContract) (w : UInt64) := r.contains w.toNat w.toNat
def Active (guards : List (Nat × Nat)) (a : Words) := ∀ g ∈ guards, a g.1 = some g.2.toUInt64
def Bounded (r : WordContract) (a : Words) := Active r.guards a → ∀ w, a r.slot = some w → Fits r w
def Populated (r : WordContract) (a : Words) := Active r.guards a → (a r.slot).isSome

def Small (gs : List (Nat × Nat)) := ∀ g ∈ gs, g.2 < UInt64.size
def Representable (r : WordContract) := r.low < UInt64.size ∧ r.high < UInt64.size

theorem accepts_iff (r : WordContract) (values : Array (Option UInt64)) :
    r.accepts values ↔
      ((∀ g ∈ r.guards, values[g.1]?.join = some g.2.toUInt64) →
        ∃ v, values[r.slot]?.join = some v ∧ r.contains v.toNat v.toNat) := by
  obtain ⟨edge,slot,low,high,wraps,gs⟩ := r
  induction gs with
  | nil =>
    cases h : values[slot]?.bind id <;> simp [Id.run,WordContract.accepts,h,WordContract.contains]
  | cons g gs ih =>
    obtain ⟨j,t⟩ := g
    by_cases h : values[j]?.bind id = some (UInt64.ofNat t)
    · simpa [WordContract.accepts,List.forIn_cons,h,WordContract.contains] using ih
    · simp [Id.run,WordContract.accepts,List.forIn_cons,h]

theorem admitted (r : WordContract) (a : Array (Option UInt64)) :
    r.accepts a ↔ Bounded r (fun i => a[i]?.join) ∧ Populated r (fun i => a[i]?.join) := by
  rw [accepts_iff]
  constructor
  · intro h
    refine ⟨fun active w at_ => ?_,fun active => Option.isSome_iff_exists.mpr ?_⟩
    · obtain ⟨v,hit,valid⟩ := h active
      exact Option.some.inj (hit.symm.trans at_) ▸ valid
    · obtain ⟨v,hit,_⟩ := h active
      exact ⟨v,hit⟩
  · intro h active
    obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp (h.2 active)
    exact ⟨v,hit,h.1 active v hit⟩

theorem Fits.of_between (region : r.contains lo hi) (low : lo ≤ x.toNat) (high : x.toNat ≤ hi) : Fits r x := by
  cases h : r.wraps <;> simp [WordContract.contains,Fits,h] at * <;> omega

theorem Fits.of_source (src : Fits r x) (ok : !r.wraps && s.contains r.low r.high) : Fits s x := by
  obtain ⟨nowrap,cover⟩ := Bool.and_eq_true_iff.mp ok
  have no : r.wraps = false := by simpa using nowrap
  simp [Fits,WordContract.contains,no] at src
  exact Fits.of_between cover src.1 src.2

theorem Fits.of_wrapped (src : Fits r x) (ok : r.wraps && s.wraps && r.high ≤ s.high && s.low ≤ r.low) : Fits s x := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  simp [Fits,WordContract.contains,ok.1.1.1,ok.1.1.2] at *
  omega

theorem word_roundtrip (h : n < UInt64.size) : n.toUInt64.toNat = n := by
  exact Nat.mod_eq_of_lt h

end ViveProofs.Packages.Refinements
