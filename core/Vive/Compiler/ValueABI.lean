-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Preflight
import Vive.Compiler.ValueABI.Codec

/-! Preflight of public value inputs in the selected Core procedure and
the worker graph prepared for a native export. -/
namespace Vive.Compiler.ValueABI
open Core

/-- At the declared arity, both workers take the valid-input path
exactly for canonical encodings of a mathematical value. -/
theorem Signature.encoding_iff (layout : Signature env fn) (arity : xs.length = layout.inputs.width) :
    layout.legal (words xs) ↔ ∃ v, layout.inputs.encode? v = some xs := by
  change layout.inputs.legal (words xs) 0 ↔ _
  rw [layout.inputs.legal_iff layout.parameters.valid, ← arity, word_window]
  exact ⟨fun ⟨v,h⟩ => ⟨v,h.serialize⟩, fun ⟨v,h⟩ => ⟨v, Shape.encode_sound h⟩⟩

/-- The check has access to exactly the raw words belonging to the
declared input. Its decision coincides with decoding that array. -/
theorem Signature.decode_iff (layout : Signature env fn) (arity : xs.length = layout.inputs.width) :
    layout.legal (words xs) ↔ (layout.inputs.decode? xs).isSome := by
  rw [layout.encoding_iff arity,Option.isSome_iff_exists]
  exact exists_congr (fun _ => layout.inputs.roundtrip layout.parameters.valid)

/-- Both workers perform precisely the expected ordered comparisons.
On a legal input they enter their respective continuations. A malformed
input reaches refusal. Each step preserves memory and the public slots. -/
def Inspects (sig : Signature env fn) (w : Words) (q : CheckedProc) (pc : Nat) :=
  ∃ dst, Path q (start q sig.inputs.width w) (sig.tests w) dst ∧
    (sig.legal w → dst.pc = pc) ∧ (¬ sig.legal w → q.code[dst.pc]? = some (.ret false))

theorem Preflight.inspects (p : Preflight sig q) (w : Words) : Inspects sig w q p.continuation.pc := by
  by_cases ok : sig.legal w
  · obtain ⟨slots, path, _⟩ := p.enter w ok
    exact ⟨_, path, fun _ => rfl, fun bad => (bad ok).elim⟩
  · obtain ⟨_, path, no⟩ := p.rejected w ok
    exact ⟨_, path, fun good => (ok good).elim, fun _ => no⟩

structure Validation (sig : Signature env fn) (proc worker : CheckedProc) where
  reference : Preflight sig proc
  lowered : Preflight sig worker

def check (sig : Signature env fn) (proc worker : CheckedProc) : Verdict (Validation sig proc worker) := do
  let reference ← (preflight sig proc).mapError fun e => {e with reason := "Reference: " ++ e.reason}
  let lowered ← (preflight sig worker).mapError fun e => {e with reason := "lowered worker: " ++ e.reason}
  return ⟨reference, lowered⟩

theorem Validation.inspects (c : Validation sig proc worker) (w : Words) :
    Inspects sig w proc c.reference.continuation.pc ∧
      Inspects sig w worker c.lowered.continuation.pc :=
  ⟨c.reference.inspects w, c.lowered.inspects w⟩

end Vive.Compiler.ValueABI
