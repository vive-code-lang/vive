-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Returned

/-!
# Partial knowledge of a serial frame

A fact can describe an exact word, vacancy, or the shape
of an aggregate with separately described children. Its
meaning permits every concrete payload in unknown positions.
The analysis uses actual frame indices, including the
reference machine's convention for missing positions.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

inductive Form
  | record | reference | storage | cells (count : Nat) | buffer (capacity : Nat) | bytes (length : Nat)
  deriving DecidableEq, Repr, BEq

inductive Fact
  | any | vacant | live | wordAny | word (value : UInt64) | group (form : Form) (children : Array Fact)
  deriving Inhabited, Repr, BEq

abbrev Store := Array Fact

def ofWords (xs : Array UInt64) : Slots := xs.map (fun w => some (.word w))
def fields (vs : List Value) : Slots := vs.toArray.map some

def members : Value → Option (Form × Slots)
  | .record xs => some (.record,fields xs)
  | .reference v => some (.reference,#[some v])
  | .indexed n xs => some (.cells n,xs)
  | .buffer n xs => some (.buffer n,xs.map some)
  | .owner _ xs => some (.storage,ofWords xs)
  | .byteView x => some (.bytes x.length,#[])
  | _ => none

inductive Holds : Fact → Option Value → Prop where
  | any : Holds .any v
  | vacant : Holds .vacant none
  | live : Holds .live (some v)
  | wordAny : Holds .wordAny (some (.word v))
  | word : Holds (.word x) (some (.word x))
  | group {fs : Store} {xs : Slots} (shape : members v = some (kind,xs)) (size : fs.size = xs.size)
      (slots : ∀ i : Nat, Holds fs[i]! xs[i]!) : Holds (.group kind fs) (some v)

structure Fits (s : Store) (t : Slots) : Prop where
  size : s.size = t.size
  at_ : ∀ i : Nat, Holds s[i]! t[i]!

theorem Fits.group (h : Fits s t) (shape : members v = some (kind,t)) : Holds (.group kind s) (some v) :=
  .group shape h.size h.at_

theorem Holds.members (seen : Holds (.group kind s) (some v)) (shape : Propagation.members v = some (k,t)) :
    k = kind ∧ Fits s t := by
  cases seen with
  | group shape' size slots =>
    cases Option.some.inj (shape.symm.trans shape')
    exact ⟨rfl,size,slots⟩

variable {s x : Store} {t y : Slots}

theorem Fits.of_each (size : s.size = t.size) (all : ∀ i, i < s.size → Holds s[i]! t[i]!) : Fits s t := by
  refine ⟨size,fun i => ?_⟩
  by_cases h : i < s.size
  · exact all i h
  rw [getElem!_neg s i h]
  exact .any

theorem Fits.set (fit : Fits s t) (one : Holds p val) (i : Nat) :
    Fits (s.set! i p) (t.set! i val) := by
  apply of_each (by simp [Array.set!_eq_setIfInBounds,fit.size])
  intro j bound
  have lim : j < s.size := by simpa [Array.set!_eq_setIfInBounds] using bound
  by_cases eq : j = i
  · subst j
    simpa [Array.set!_eq_setIfInBounds,getElem!_def,Array.getElem?_setIfInBounds_self,←fit.size,lim] using one
  · simpa [Array.set!_eq_setIfInBounds,getElem!_def,Array.getElem?_setIfInBounds_ne,eq,Ne.symm eq] using fit.at_ j

theorem Fits.append (a : Fits s t) (b : Fits x y) : Fits (s++x) (t++y) := by
  apply of_each (by simp [a.size,b.size])
  intro i _
  by_cases lt : i < s.size
  · simpa [getElem!_def,Array.getElem?_append_left lt,Array.getElem?_append_left (show i < t.size by rwa [←a.size])] using a.at_ i
  · have h := Nat.le_of_not_gt lt
    simpa [getElem!_def,Array.getElem?_append_right h,Array.getElem?_append_right (show t.size ≤ i by rwa [←a.size]),←a.size] using b.at_ (i-s.size)

theorem Fits.replicated (one : Holds p v) (n : Nat) : Fits (Array.replicate n p) (Array.replicate n v) := by
  apply of_each (by simp)
  intro i h
  simp only [Array.size_replicate] at h
  simpa [getElem!_def,h] using one

theorem Fits.unknown (s : Slots) : Fits (Array.replicate s.size .any) s := by
  apply of_each (by simp)
  intro i h
  simp only [Array.size_replicate] at h
  simpa [getElem!_def,h] using (Holds.any (v := s[i]!))

def select (f : Fact) (kind : Form) (i : Nat) :=
  match f with
  | .group k fs => if kind = k then fs[i]! else .any
  | _ => .any

theorem Holds.select (h : Holds p (some v)) (shape : Propagation.members v = some (k,t)) (i : Nat) :
    Holds (Propagation.select p k i) t[i]! := by
  cases p <;> try exact .any
  obtain ⟨rfl,fit⟩ := h.members shape
  simpa [Propagation.select] using fit.at_ i

theorem Fits.read (f : Fits s t) (h : liveAt t i = .ok v) : Holds s[i]! (some v) := by
  simpa only [FrameOccupancy.Composition.source_slot h] using f.at_ i

end ViveProofs.Ownership.Termination.Propagation
