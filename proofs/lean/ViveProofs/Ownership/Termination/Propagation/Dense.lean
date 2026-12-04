-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Storage

/-!
# Exact occupancy across buffer put and take

A buffer with known length and capacity determines
whether a put or take can proceed. Each successful
transfer establishes the new length, independently
of the transferred value.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

theorem Fits.buffer (h : Fits s t) (k : block s i = some (.buffer n,fs)) (r : readBuffer t i = .ok (num,cells)) :
    n = num ∧ fs.size = cells.size := by
  obtain ⟨v,read,got⟩ := Result.bind_ok r
  obtain ⟨_,sh,fit⟩ := h.describe read k
  cases v <;> try contradiction
  case reference target =>
    cases target <;> try contradiction
    cases Option.some.inj sh
    cases Except.ok.inj got
    exact ⟨rfl,by simpa using fit.size⟩
  cases Option.some.inj sh
  cases Except.ok.inj got
  exact ⟨rfl,by simpa using fit.size⟩

def counted (cap size : Nat) := Fact.group (.buffer cap) (Array.replicate size .any)

theorem knownBuffer (vs : Array Value) : Holds (counted cap vs.size) (some (.buffer cap vs)) := by
  have h := Fits.unknown (vs.map some)
  rw [Array.size_map] at h
  exact h.group rfl

def fill (s : Store) (i j : Nat) (k : block s i = some (.buffer n,fs)) : Primitive s (.put i j) :=
  if full : fs.size ≥ n then
    certain s _ false s (by
      intro _ _ _ _ fit raw
      obtain ⟨⟨cap,vs⟩,r,more⟩ := Result.bind_ok raw
      obtain ⟨rfl,len⟩ := fit.buffer k r
      simp only [←len,full,↓reduceIte] at more
      cases Except.ok.inj more
      exact ⟨rfl,fit⟩)
  else
    certain s _ true ((s.set! j .vacant).set! i (counted n (fs.size+1))) (by
      intro _ _ _ _ fit raw
      obtain ⟨⟨cap,vs⟩,r,more⟩ := Result.bind_ok raw
      obtain ⟨rfl,len⟩ := fit.buffer k r
      simp only [←len,full,↓reduceIte] at more
      obtain ⟨_,_,obs⟩ := Result.bind_ok more
      obtain ⟨v,_,yes⟩ := Result.bind_ok obs
      cases Except.ok.inj yes
      rw [len]
      exact ⟨rfl,(fit.set .vacant _).set (by simpa using knownBuffer (cap := n) (vs.push v)) _⟩)

def remove (s : Store) (i j : Nat) (k : block s i = some (.buffer n,fs)) : Primitive s (.take i j) :=
  if empty_ : fs.size = 0 then
    certain s _ false s (by
      intro _ _ _ _ fit raw
      obtain ⟨⟨cap,vs⟩,r,more⟩ := Result.bind_ok raw
      obtain ⟨rfl,len⟩ := fit.buffer k r
      have e : vs = #[] := Array.eq_empty_of_size_eq_zero (len.symm.trans empty_)
      subst vs
      cases Except.ok.inj more
      exact ⟨rfl,fit⟩)
  else
    certain s _ true ((s.set! i (counted n (fs.size-1))).set! j .live) (by
      intro _ _ _ _ fit raw
      obtain ⟨⟨cap,vs⟩,r,more⟩ := Result.bind_ok raw
      obtain ⟨rfl,len⟩ := fit.buffer k r
      have l : vs.size-1 < vs.size := by omega
      have h : vs.back? = some vs[vs.size-1] := by simp [Array.back?,l]
      simp only [h] at more
      cases Except.ok.inj more
      rw [len]
      exact ⟨rfl,(fit.set (by simpa using knownBuffer (cap := n) vs.pop) _).set .live _⟩)

def dense : Reader
  | s,.put i j => do
    let ⟨(.buffer _,_),k⟩ ← (block s i).attach | none
    return fill s i j k
  | s,.take i j => do
    let ⟨(.buffer _,_),k⟩ ← (block s i).attach | none
    return remove s i j k
  | _,_ => none

end ViveProofs.Ownership.Termination.Propagation
