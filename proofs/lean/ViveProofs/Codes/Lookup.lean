-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Literals
import ViveProofs.Codes.Lookup.Origin
import ViveProofs.Text.UTF8
import ViveProofs.Surface.Frontend

namespace ViveProofs.Codes.Lookup

open Vive.Core Reference

theorem bytes_inj {x y : String} (same : bytes x = bytes y) : x = y := by
  have array : x.toUTF8.data = y.toUTF8.data := Array.toList_inj.mp same
  have full : x.toUTF8 = y.toUTF8 := congrArg ByteArray.mk array
  simpa using congrArg String.fromUTF8? full

/-- A lookup family and its selected implementation in one captured file closure. -/
structure Certificate (files : Vive.Source.Files) (root : String) extends Surface.Translation files root where
  proc : CheckedProc
  entry : selected.graph.findProc? root = some proc
  source : Origin files proc
  kernel : Worker selected.graph proc
  valid : Valid kernel.image source.group source.keys

/-- Read the original family's rows and the selected implementation's instructions.
    Validating each declared hit proves both directions for every possible input. -/
def certify (files : Vive.Source.Files) (root : String) : Result (Certificate files root) := do
  let t ← Surface.certify files root
  match found : t.selected.graph.findProc? root with
  | none => throw s!"missing lookup entry '{root}'"
  | some q =>
    let some source := origin? files q | throw s!"missing code family at {q.decl.location}"
    let labels ← Vive.Surface.Frame.CodeLookup.keys source.doc source.field
    let some k := worker? t.selected.graph q labels | throw s!"unsupported code lookup body '{root}'"
    if valid : Valid k.image source.group source.keys then return ⟨t,q,found,source,k,valid⟩
    throw s!"lookup tables for '{root}' disagree with family '{source.family}'"

variable (cert : Certificate files root) (a : Input)

theorem Certificate.terminates : ∃ out, Returns cert.selected.graph cert.proc a out :=
  ⟨_,cert.kernel.run a⟩

/-- Success gives exactly the declared value of the member whose key
    equals the full borrowed byte sequence. -/
theorem Certificate.hit_iff (tag : UInt64) : Returns cert.selected.graph cert.proc a (some tag) ↔
    ∃ name, cert.source.keys name tag.toNat = some a.data ∧ Has cert.source.tokens name tag.toNat :=
  (cert.kernel.returns_iff a).trans (query_iff cert.source.indexed cert.valid ..)

theorem Certificate.spelling_iff (plain : cert.source.field = none) (tag : UInt64) :
    Returns cert.selected.graph cert.proc a (some tag) ↔
      ∃ name, bytes name = a.data ∧ Has cert.source.tokens name tag.toNat := by
  simp [cert.hit_iff,Origin.keys,plain,keysFor]

theorem Certificate.text_iff (plain : cert.source.field = none) (input : a.data = bytes name) (tag : UInt64) :
    Returns cert.selected.graph cert.proc a (some tag) ↔ Has cert.source.tokens name tag.toNat := by
  rw [cert.spelling_iff a plain,input]
  exact ⟨fun ⟨_,eq,h⟩ => bytes_inj eq ▸ h, fun h => ⟨_,rfl,h⟩⟩

/-- A search by column compares the exact decoded byte literal of the
    indexed source row, including embedded NUL and non-text bytes. -/
theorem Certificate.label_iff (column : cert.source.field = some field) (tag : UInt64) :
    Returns cert.selected.graph cert.proc a (some tag) ↔
      ∃ name, Label cert.source.doc field name tag.toNat a.data ∧ Has cert.source.tokens name tag.toNat := by
  simp [cert.hit_iff,Origin.keys,column,Lookup.label_iff]

/-- Ordinary refusal is equivalent to absence from the lexical vocabulary. -/
theorem Certificate.refuses_iff : Returns cert.selected.graph cert.proc a none ↔
    ∀ name i, Has cert.source.tokens name i → cert.source.keys name i ≠ some a.data :=
  (cert.kernel.returns_iff a).trans (miss_iff cert.source.indexed cert.valid ..)

theorem Certificate.nonempty (entry : Has cert.source.tokens name i) :
    ∃ bs, cert.source.keys name i = some bs ∧ bs ≠ [] :=
  cert.valid.available cert.source.indexed entry

theorem Certificate.unique (first : Has cert.source.tokens x i) (second : Has cert.source.tokens y j)
    (same : cert.source.keys x i = cert.source.keys y j) : x = y ∧ i = j :=
  cert.valid.unique cert.source.indexed first second same

end ViveProofs.Codes.Lookup
