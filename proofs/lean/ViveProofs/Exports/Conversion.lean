-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Source
import ViveProofs.Arithmetic.Conversion.Library
import Vive.Core.Reference.Fuel

/-!
# Public C results of numerical word libraries

`certifyFile` traces the actual source translation and public C
export. It verifies the declared formula on the original worker,
the operand and result carriers, and the existing exporter's
correspondence for all private workers.

For a declared mathematical law, `delivered_iff` gives the only
possible terminal status and complete caller store of the parsed
C function. Every vector of 64-bit operands is admissible, and
the caller supplies a writable 64-bit result position. `returned_iff`
and `pair_iff` specialize this to unary and binary functions.
-/

namespace ViveProofs.Exports.Conversion

open Vive.Core Reference
open Vive.C.Scalar (Store put)
open Vive.Compiler.Correspondence.Conversion (Verified Schema)
open Arithmetic.Conversion (Law WordLaw PairLaw single pair tuple words)
open Renderer (word_range intWord_nat)

structure CertifiedFile (files : Vive.Source.Files) (name : String) (request : Request) (schema : Schema n) where
  translation : Surface.Translation files name
  code : Exports.Certified translation.selected request
  spec : Verified translation.selected.graph code.original schema
  parameter : code.call.inputs = List.replicate n .word
  result : code.call.adapter.result = .u64

def certifyFile (files : Vive.Source.Files) (name : String) (request : Request) (schema : Schema n) :
    Result (CertifiedFile files name request schema) := do
  let tr ← Surface.certify files name
  let code ← Exports.certify tr.selected request
  let some spec := schema.program? tr.selected.graph code.original | throw s!"'{name}' has a different result formula"
  if h : code.call.inputs = List.replicate n .word ∧ code.call.adapter.result = .u64 then return ⟨tr, code, spec, h.1, h.2⟩
  throw s!"'{name}' has a different exported signature"

def incomingWords (xs : Vector UInt64 n) : List Int := xs.toList.map fun w => (w.toNat : Int)
def incoming (x : UInt64) := incomingWords (single x)
def incomingPair (x y : UInt64) := incomingWords (pair (x,y))

private theorem bound (xs : Vector UInt64 n) :
    Carriers (List.replicate n .word) (incomingWords xs) ∧ valid (List.replicate n .word) (incomingWords xs) := by
  have ok : ∀ (i : Nat) d, (List.replicate n IntDomain.word)[i]? = some d →
      ∃ v, (incomingWords xs)[i]? = some v ∧ d = .word ∧ Arithmetic.InRange d.rep v := by
    intro i d hit
    have inside : i < n := by simpa using (List.getElem?_eq_some_iff.mp hit).1
    have lt : i < xs.toList.length := by simpa using inside
    have type : d = .word := by simpa [List.getElem?_replicate, inside] using hit.symm
    subst d
    exact ⟨_, by simp [incomingWords, getElem?_pos xs.toList i lt], rfl, word_range xs[i]⟩
  constructor
  · refine ⟨by simp [incomingWords], fun i d hit => ?_⟩
    obtain ⟨v, val, _, range⟩ := ok i d hit
    exact ⟨v, val, range⟩
  · apply valid_iff.mpr
    intro i d hit
    obtain ⟨v, val, rfl, range⟩ := ok i d hit
    exact ⟨v, val, range⟩

private theorem actual (xs : Vector UInt64 n) :
    arguments (List.replicate n .word) (incomingWords xs) = words xs := by
  apply Array.ext_getElem?
  intro i
  by_cases h : i < n
  · have lt : i < xs.toList.length := by simpa using h
    have d : (List.replicate n IntDomain.word)[i]? = some .word := by simp [List.getElem?_replicate, h]
    have w : (incomingWords xs)[i]? = some (xs[i].toNat : Int) := by simp [incomingWords, getElem?_pos xs.toList i lt]
    rw [argument d w, intWord_nat]
    change some (some (Value.word xs[i])) = _
    simp [words, tuple, h, List.getElem?_append, getElem?_pos xs.toList i lt]
  · by_cases last : i = n
    · unfold arguments
      rw [Array.getElem?_push]
      simp [words, tuple, last]
    · have size : (words xs).size = n+1 := by simp [words, tuple]
      rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by omega)]

def publication (caller : Store) (dst n : Nat) := put caller dst ⟨.u64, some n, true⟩

private theorem writes (delivers : Publication .u64 i dst caller slots true out)
    (observed : hostResult dst true out = some val) : out = publication caller dst (UInt64.toNat val) := by
  cases delivers with
  | published result fit repr =>
    simp [hostResult, put] at observed
    unfold publication
    rw [← observed, Renderer.Workers.decoded _ fit]

variable {spec : Schema n} {args : α → Vector UInt64 n} {fn : α → Nat} (c : CertifiedFile files root request spec)

private theorem supplied (x : Vector UInt64 n) : Carriers c.code.call.inputs (incomingWords x) ∧ valid c.code.call.inputs (incomingWords x) := by
  rw [c.parameter]
  exact bound x

private theorem answer (law : Law spec args fn) (x : α) :
    ∃ v, Answer c.translation.selected.graph root policy (arguments c.code.call.inputs (incomingWords (args x))) m
      c.code.call.inputs.length true (some v) ∧ v.toNat = fn x := by
  obtain ⟨s, v, ran, result, eq⟩ := Arithmetic.Conversion.result (policy := policy) (m := m) (extra := 0) c.spec law x
  rw [c.parameter, actual, List.length_replicate]
  refine ⟨v, ⟨s, (completed_iff_exec c.code.found).mpr ⟨_, ran⟩, ?_⟩, eq⟩
  change sourceResult n true s = _
  simp only [sourceResult, ↓reduceIte, ← CallInventory.value_eq_join, result]
  rfl

private theorem publishes (ready : Writable .u64 dst caller) (x : Vector UInt64 n)
    (ran : c.code.run (incomingWords x) dst caller fuel = .returned true store)
    (val : hostResult dst true store = some bits) : store = publication caller dst bits.toNat := by
  obtain ⟨range, valid⟩ := supplied c x
  have h := c.code.agreement (policy := {}) (m := {}) range valid (c.result ▸ ready) fuel
  rw [ran] at h
  obtain ⟨_, _, pub⟩ := h
  rw [c.result] at pub
  exact writes pub val

/-- The emitted public C function terminates, returns success and
    stores precisely the mathematical value in the destination. -/
theorem delivered (law : Law spec args fn) (x : α) (ready : Writable .u64 dst caller) :
    ∃ fuel, c.code.run (incomingWords (args x)) dst caller fuel = .returned true (publication caller dst (fn x)) := by
  obtain ⟨bits, computed, exact⟩ := answer c (policy := {}) (m := {}) law x
  obtain ⟨range, valid⟩ := supplied c (args x)
  obtain ⟨fuel, out, ran, get⟩ := (c.code.selected_iff range valid (c.result ▸ ready)).mpr computed
  rw [publishes c ready (args x) ran get, exact] at ran
  exact ⟨fuel, ran⟩

/-- For a legal public invocation this is the only possible completed
    C result. In particular all other objects retain their contents. -/
theorem delivered_iff (law : Law spec args fn) (x : α) (ready : Writable .u64 dst caller) :
    (∃ fuel, c.code.run (incomingWords (args x)) dst caller fuel = .returned ok out) ↔
      ok = true ∧ out = publication caller dst (fn x) := by
  constructor
  · rintro ⟨k, ran⟩
    obtain ⟨range, valid⟩ := supplied c (args x)
    have selected := (c.code.selected_iff (policy := {}) (m := {}) range valid (c.result ▸ ready)).mp
      ⟨k, out, ran, rfl⟩
    rw [c.parameter, actual, List.length_replicate] at selected
    obtain ⟨s, done, read⟩ := selected
    obtain ⟨_, finish⟩ := (completed_iff_exec c.code.found).mp done
    obtain ⟨expected, word, exact, value, bits⟩ := Arithmetic.Conversion.result (policy := {}) (m := {}) (extra := 0) c.spec law x
    cases Machine.exec_unique exact finish
    change sourceResult n true _ = hostResult dst true out at read
    simp only [sourceResult, ↓reduceIte, ← CallInventory.value_eq_join, value] at read
    rw [← bits]
    exact ⟨rfl, publishes c ready (args x) ran (bits := word) read.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact delivered c law x ready

variable {s : Schema} {f : UInt64 → Nat}

theorem returned (cert : CertifiedFile files root request s) (law : WordLaw s f) (x : UInt64)
    (ready : Writable .u64 dst caller) :
    ∃ fuel, cert.code.run (incoming x) dst caller fuel = .returned true (publication caller dst (f x)) :=
  delivered cert law x ready

theorem returned_iff (cert : CertifiedFile files root request s) (law : WordLaw s f) (x : UInt64)
    (ready : Writable .u64 dst caller) :
    (∃ fuel, cert.code.run (incoming x) dst caller fuel = .returned ok out) ↔
      ok = true ∧ out = publication caller dst (f x) :=
  delivered_iff cert law x ready

theorem pair_iff (cert : CertifiedFile files root request t) (law : PairLaw t g) (x y : UInt64)
    (ready : Writable .u64 dst caller) :
    (∃ fuel, cert.code.run (incomingPair x y) dst caller fuel = .returned ok out) ↔
      ok = true ∧ out = publication caller dst (g x y) :=
  delivered_iff cert law (x,y) ready

end ViveProofs.Exports.Conversion
