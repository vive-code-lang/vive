-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Run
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
  kernel : Kernel selected.graph proc
  valid : Valid kernel.image source.group

/-- Read the original family's rows and the selected implementation's actual tables.
    Validating each declared hit proves both directions for every possible input. -/
def certify (files : Vive.Source.Files) (root : String) : Result (Certificate files root) := do
  let t ← Surface.certify files root
  match found : t.selected.graph.findProc? root with
  | none => throw s!"missing lookup entry '{root}'"
  | some q =>
    let some source := origin? files q | throw s!"missing code family at {q.decl.location}"
    let some k := kernel? t.selected.graph q | throw s!"unsupported code lookup body '{root}'"
    if valid : Valid k.image source.group then return ⟨t,q,found,source,k,valid⟩
    throw s!"lookup tables for '{root}' disagree with family '{source.family}'"

variable (cert : Certificate files root) (a : Input)

theorem Certificate.terminates : ∃ out, Returns cert.selected.graph cert.proc a out :=
  ⟨_,cert.kernel.run a⟩

/-- Success gives exactly the declared value of the member spelled by the
    borrowed bytes. The statement also covers byte strings outside UTF-8. -/
theorem Certificate.hit_iff (tag : UInt64) : Returns cert.selected.graph cert.proc a (some tag) ↔
    ∃ name, bytes name = a.data ∧ Has cert.source.tokens name tag.toNat :=
  (cert.kernel.returns_iff a).trans (query_iff cert.source.indexed cert.valid ..)

theorem Certificate.text_iff (input : a.data = bytes name) (tag : UInt64) :
    Returns cert.selected.graph cert.proc a (some tag) ↔ Has cert.source.tokens name tag.toNat := by
  rw [cert.hit_iff,input]
  exact ⟨fun ⟨_,eq,h⟩ => bytes_inj eq ▸ h, fun h => ⟨_,rfl,h⟩⟩

/-- Ordinary refusal is equivalent to absence from the lexical vocabulary. -/
theorem Certificate.refuses_iff : Returns cert.selected.graph cert.proc a none ↔
    ∀ name i, Has cert.source.tokens name i → bytes name ≠ a.data :=
  (cert.kernel.returns_iff a).trans (miss_iff cert.source.indexed cert.valid ..)

end ViveProofs.Codes.Lookup
