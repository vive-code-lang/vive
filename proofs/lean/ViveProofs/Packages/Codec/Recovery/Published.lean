-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Publication.Imports
import ViveProofs.Packages.Codec.Recovery.Edits

/-! Producer-issued imports have checked headers. For a successful
    preparation these headers and the current declarations determine
    every physical call signature. The remaining receipt checks pertain
    to the printed key and the metadata in its companion header. -/
namespace ViveProofs.Packages.Codec.Recovery
open Vive.Core
open Publication
open Publication.Naming (Dependencies)
open Cost.Cache (Request Job)
open Diagnostics.Editor (Returned)
open Vive.Compiler.Package (SourceRequest Admitted admitSources)
open Vive.Compiler.Package.MemoFile (Contents)

theorem supplied {r : Request} (deps : Dependencies r.dependencies) (ok : r.prepare = .ok j) : Indexed j.batch := by
  apply indexed j ok
  intro d m
  have h := Naming.batch deps ok d m
  exact ⟨h.named,h.2.exits⟩

theorem resolves_iff {r : Request} (deps : Dependencies r.dependencies) (ok : r.prepare = .ok j) :
    Resolves j ↔ Printed j := by
  constructor
  · exact fun h _ mem => (h _ mem).1
  intro h x mem
  cases x with
  | error _ => exact True.intro
  | ok b => exact ⟨h b mem,available (supplied deps ok)⟩

theorem certify_published {r : Request} (deps : Dependencies r.dependencies) (ok : r.prepare = .ok j) :
    (certify r xs inc).isOk ↔ Printed j ∧ Labels xs inc := by
  rw [certify_iff,ok]
  simp only [Except.ok.injEq,exists_eq_left',resolves_iff deps ok]

theorem source_receipt {c : Contents} {p : Admitted} (headers : Dependencies deps)
    (run : Returned (admitSources req deps c.previous.toList overlay) u p v) :
    ∃ j, (Memo.job req deps p).prepare = .ok j ∧
      ((inspect req deps c p inc).isOk ↔ Printed j ∧ Labels (Memo.publication p.product c inc) inc) := by
  have made : (Memo.job req deps p).produce c.previous.toList (Memo.refinement p) = .ok p.product :=
    Loader.admitted_product run
  obtain ⟨j,_,ok,_⟩ := Cost.Cache.written made
  exact ⟨j,ok,certify_published headers ok⟩

end ViveProofs.Packages.Codec.Recovery
