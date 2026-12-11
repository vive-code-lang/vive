-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Frontend
import ViveProofs.Arithmetic.Conversion.Input
import ViveProofs.Arithmetic.Conversion.Path

/-!
# Mathematical return values of authored word libraries

The source certificate binds a declared interface and a result tree
to the selected procedure of the supplied source files. The verified
instruction budget counts nested ordinary calls. A `Law` gives the
mathematical interpretation of the tree on a vector of input words.
`File.delivers` yields a successful Reference return with the exact
natural result in the public output slot and the original memory.
-/

namespace ViveProofs.Arithmetic.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open FrameOccupancy.Composition (Inputs)

def single (x : UInt64) := #v[x]
def pair (x : UInt64 × UInt64) := #v[x.1,x.2]

/-- The formula always yields a word encoding the given natural
    number exactly. Its live parameters hold the indicated operands. -/
structure Law (schema : Schema n) (args : α → Vector UInt64 n) (fn : α → Nat) : Prop where
  input : schema.input = .word
  output : schema.output = .word
  value : ∀ x, ∃ y, schema.tree.eval (inputs (words (args x))) = some (.word y) ∧ y.toNat = fn x

abbrev WordLaw (spec : Schema) := Law spec single
abbrev PairLaw (spec : Schema 2) (fn : UInt64 → UInt64 → Nat) := Law spec pair (fun x => fn x.1 x.2)

def Delivered (p : Checked) (q : CheckedProc) (policy : RunPolicy) (m : Memory) (fuel : Nat)
    (xs : Vector UInt64 n) (result : Nat) :=
  ∃ slots bits, Machine.exec p policy fuel (Machine.frame q (words xs)) [] m = .ok (.returned true slots, m) ∧
    slots[n]! = some (.word bits) ∧ bits.toNat = result

abbrev Returned (p : Checked) (q : CheckedProc) (policy : RunPolicy) (m : Memory) (fuel : Nat)
    (x : UInt64) (result : Nat) := Delivered p q policy m fuel (single x) result

variable {schema : Schema n} {args : α → Vector UInt64 n} {fn : α → Nat}

theorem result (spec : Verified p q schema) (law : Law schema args fn) (x : α) :
    Delivered p q policy m (extra + spec.program.fuel) (args x) (fn x) := by
  obtain ⟨y, val, bits⟩ := law.value x
  obtain ⟨ok, slots, run, published⟩ :=
    program (policy := policy) (m := m) (extra := extra) spec.program (supply_words spec.interface law.input (args x))
  rw [val] at published
  have success : ok = true := published.1
  exact ⟨slots, y, success ▸ run, published.2 success, bits⟩

structure File (files : Vive.Source.Files) (name : String) (schema : Schema n) where
  translation : ViveProofs.Surface.Translation files name
  proc : CheckedProc
  selected : translation.selected.graph.findProc? name = some proc
  spec : Verified translation.selected.graph proc schema

def certifyFile (files : Vive.Source.Files) (name : String) (schema : Schema n) : Result (File files name schema) := do
  let tr ← ViveProofs.Surface.certify files name
  let some ⟨q, selected⟩ := (tr.selected.graph.findProc? name).attach | throw s!"missing procedure '{name}'"
  let some spec := schema.program? tr.selected.graph q | throw s!"'{name}' has a different result formula"
  return ⟨tr, q, selected, spec⟩

theorem File.delivers (f : File files name schema) (law : Law schema args fn) (x : α) :
    Delivered f.translation.selected.graph f.proc policy m (extra+f.spec.program.fuel) (args x) (fn x) :=
  result f.spec law x

variable {s : Schema} {f : UInt64 → Nat}

theorem WordLaw.supply (law : WordLaw s f) (api : Interface d s) (x : UInt64) : Inputs rs d (unary (.word x)) :=
  supply_words api law.input (single x)

theorem word_result (spec : Verified p q s) (law : WordLaw s f) (x : UInt64) :
    Returned p q policy m (extra+spec.program.fuel) x (f x) := result spec law x

theorem File.returns (file : File files name s) (law : WordLaw s f) (x : UInt64) :
    Returned file.translation.selected.graph file.proc policy m (extra+file.spec.program.fuel) x (f x) :=
  file.delivers law x

end ViveProofs.Arithmetic.Conversion
