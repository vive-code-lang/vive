-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Source
import ViveProofs.Arithmetic.Conversion.Library
import Vive.Core.Reference.Fuel

/-!
# Public C result of a unary numerical library conversion

`certifyFile` traces the actual source translation and public C
export. It verifies the unary conversion formula on the original
worker, the full-word input and output carriers, and the existing
exporter's correspondence for all private workers.

For a declared mathematical law, `returned_iff` gives the only
possible terminal status and complete caller store of the parsed C
function. Every 64-bit input is admissible, and the caller supplies
a writable 64-bit result position. The theorem concerns execution
in the scalar C model of the actual exported function texts.
-/

namespace ViveProofs.Exports.Conversion

open Vive.Core Reference
open Vive.C.Scalar (Store put)
open Vive.Compiler.Correspondence.Conversion (Verified Schema)
open Arithmetic.Conversion (WordLaw unary word_result)
open Renderer (word_range intWord_nat)

structure CertifiedFile (files : Vive.Source.Files) (name : String) (request : Request) (schema : Schema) where
  translation : Surface.Translation files name
  code : Exports.Certified translation.selected request
  spec : Verified translation.selected.graph code.original schema
  parameter : code.call.inputs = [.word]
  result : code.call.adapter.result = .u64

def certifyFile (files : Vive.Source.Files) (name : String) (request : Request) (schema : Schema) :
    Result (CertifiedFile files name request schema) := do
  let tr ← Surface.certify files name
  let code ← Exports.certify tr.selected request
  let some spec := schema.program? tr.selected.graph code.original | throw s!"'{name}' has a different result formula"
  if h : code.call.inputs = [.word] ∧ code.call.adapter.result = .u64 then return ⟨tr, code, spec, h.1, h.2⟩
  throw s!"'{name}' has a different exported signature"

def incoming (x : UInt64) : List Int := [x.toNat]

private theorem bound (x : UInt64) : Carriers [.word] (incoming x) ∧ valid [.word] (incoming x) := by
  have carrier := word_range x
  constructor
  · refine ⟨rfl, fun i d hit => ?_⟩
    cases i with
    | zero => cases hit; exact ⟨_, rfl, carrier⟩
    | succ => simp at hit
  · apply valid_iff.mpr
    intro i d hit
    cases i with
    | zero => cases hit; exact ⟨_, rfl, carrier⟩
    | succ => simp at hit

private theorem actual (x : UInt64) : arguments [.word] (incoming x) = unary (.word x) := by
  change #[some (Value.word (intWord (x.toNat : Int))), none] = _
  rw [intWord_nat]
  rfl

def publication (caller : Store) (dst n : Nat) := put caller dst ⟨.u64, some n, true⟩

private theorem writes (delivers : Publication .u64 i dst caller slots true out)
    (observed : hostResult dst true out = some val) : out = publication caller dst (UInt64.toNat val) := by
  cases delivers with
  | published result fit repr =>
    simp [hostResult, put] at observed
    unfold publication
    rw [← observed, Renderer.Workers.decoded _ fit]

variable {spec : Schema} (c : CertifiedFile files root request spec)

private theorem supplied (x : UInt64) : Carriers c.code.call.inputs (incoming x) ∧ valid c.code.call.inputs (incoming x) := by
  rw [c.parameter]
  exact bound x

private theorem answer (law : WordLaw spec fn) (x : UInt64) :
    ∃ v, Answer c.translation.selected.graph root policy (arguments c.code.call.inputs (incoming x)) m
      c.code.call.inputs.length true (some v) ∧ v.toNat = fn x := by
  obtain ⟨s, v, ran, result, eq⟩ := word_result (policy := policy) (m := m) (extra := 0) c.spec law x
  rw [c.parameter, actual]
  refine ⟨v, ⟨s, (completed_iff_exec c.code.found).mpr ⟨_, ran⟩, ?_⟩, eq⟩
  change sourceResult 1 true s = _
  simp only [sourceResult, ↓reduceIte, ← CallInventory.value_eq_join, result]
  rfl

private theorem publishes (ready : Writable .u64 dst caller) (x : UInt64)
    (ran : c.code.run (incoming x) dst caller fuel = .returned true store)
    (val : hostResult dst true store = some bits) : store = publication caller dst bits.toNat := by
  obtain ⟨range, valid⟩ := supplied c x
  have h := c.code.agreement (policy := {}) (m := {}) range valid (c.result ▸ ready) fuel
  rw [ran] at h
  obtain ⟨_, _, pub⟩ := h
  rw [c.result] at pub
  exact writes pub val

/-- The emitted public C function terminates, returns success and
    stores precisely the mathematical value in the destination. -/
theorem returned (law : WordLaw spec fn) (x : UInt64) (ready : Writable .u64 dst caller) :
    ∃ fuel, c.code.run (incoming x) dst caller fuel = .returned true (publication caller dst (fn x)) := by
  obtain ⟨bits, computed, exact⟩ := answer c (policy := {}) (m := {}) law x
  obtain ⟨range, valid⟩ := supplied c x
  obtain ⟨fuel, out, ran, get⟩ := (c.code.selected_iff range valid (c.result ▸ ready)).mpr computed
  rw [publishes c ready x ran get, exact] at ran
  exact ⟨fuel, ran⟩

/-- For a legal public invocation this is the only possible completed
    C result. In particular all other objects retain their contents. -/
theorem returned_iff (law : WordLaw spec fn) (x : UInt64) (ready : Writable .u64 dst caller) :
    (∃ fuel, c.code.run (incoming x) dst caller fuel = .returned ok out) ↔
      ok = true ∧ out = publication caller dst (fn x) := by
  constructor
  · rintro ⟨k, ran⟩
    obtain ⟨range, valid⟩ := supplied c x
    have selected := (c.code.selected_iff (policy := {}) (m := {}) range valid (c.result ▸ ready)).mp
      ⟨k, out, ran, rfl⟩
    rw [c.parameter, actual] at selected
    obtain ⟨s, done, read⟩ := selected
    obtain ⟨_, finish⟩ := (completed_iff_exec c.code.found).mp done
    obtain ⟨expected, word, exact, value, bits⟩ := word_result (policy := {}) (m := {}) (extra := 0) c.spec law x
    cases Machine.exec_unique exact finish
    change sourceResult 1 true _ = hostResult dst true out at read
    simp only [sourceResult, ↓reduceIte, ← CallInventory.value_eq_join, value] at read
    rw [← bits]
    exact ⟨rfl, publishes c ready x ran (bits := word) read.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact returned c law x ready

end ViveProofs.Exports.Conversion
