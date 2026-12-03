-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Input
import ViveProofs.Arithmetic.Conversion.Path

/-!
# Mathematical return values of authored unary word libraries

The source certificate binds a declared interface and a result tree
to the selected procedure of the supplied source files. The verified
instruction budget counts nested ordinary calls. A `WordLaw` gives
the mathematical interpretation of the tree on the raw input word.
`File.returns` yields a successful Reference return with the exact
natural result in the public output slot and the original memory.
-/

namespace ViveProofs.Arithmetic.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open FrameOccupancy.Composition (Inputs)

/-- The formula always yields a word encoding the given natural
    number exactly. The signature has one live word input. -/
structure WordLaw (schema : Schema) (fn : UInt64 → Nat) : Prop where
  input : schema.input = .word
  output : schema.output = .word
  value : ∀ x, ∃ y, schema.tree.eval (inputs (unary (.word x))) = some (.word y) ∧ y.toNat = fn x

theorem WordLaw.supply (law : WordLaw spec fn) (api : Interface d spec) (w : UInt64) :
    Inputs rs d (unary (.word w)) :=
  Conversion.supply api (by rw [law.input]; rfl) (by rw [law.input]; exact .word)

def Returned (p : Checked) (q : CheckedProc) (policy : RunPolicy) (m : Memory) (fuel : Nat) (x : UInt64) (result : Nat) :=
  ∃ slots bits, Machine.exec p policy fuel (Machine.frame q (unary (.word x))) [] m = .ok (.returned true slots, m) ∧
    slots[1]! = some (.word bits) ∧ bits.toNat = result

theorem word_result (spec : Verified p q schema) (law : WordLaw schema fn) (x : UInt64) :
    Returned p q policy m (extra + spec.program.fuel) x (fn x) := by
  obtain ⟨y, val, bits⟩ := law.value x
  obtain ⟨ok, slots, run, published⟩ :=
    program (policy := policy) (m := m) (extra := extra) spec.program (law.supply spec.interface x)
  rw [val] at published
  have success : ok = true := published.1
  exact ⟨slots, y, success ▸ run, published.2 success, bits⟩

structure File (files : Vive.Source.Files) (name : String) (schema : Schema) where
  translation : ViveProofs.Surface.Translation files name
  proc : CheckedProc
  selected : translation.selected.graph.findProc? name = some proc
  spec : Verified translation.selected.graph proc schema

def certifyFile (files : Vive.Source.Files) (name : String) (schema : Schema) : Result (File files name schema) := do
  let tr ← ViveProofs.Surface.certify files name
  let some ⟨q, selected⟩ := (tr.selected.graph.findProc? name).attach | throw s!"missing procedure '{name}'"
  let some spec := schema.program? tr.selected.graph q | throw s!"'{name}' has a different result formula"
  return ⟨tr, q, selected, spec⟩

theorem File.returns (f : File files name schema) (law : WordLaw schema fn) (x : UInt64) :
    Returned f.translation.selected.graph f.proc policy m (extra+f.spec.program.fuel) x (fn x) :=
  word_result f.spec law x

end ViveProofs.Arithmetic.Conversion
