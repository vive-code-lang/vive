-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Store
import ViveProofs.Packages.Codec.Memo.Reuse

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Memo (OutputRow publication)
open Vive.Compiler.Package (SourceRequest Admitted AdmissionRequest admitSources invokeReference)
open Vive.Compiler.Package.MemoFile (Contents read)
open Diagnostics.Editor (Returned)

theorem frozen (seen : Memo.Inputs path req deps c u v) : Memo.Frozen c := by
  obtain ⟨_,_,_,_,h⟩ := seen
  exact (Memo.file h).1

theorem new_store (initial : Image) : Installed {} initial := by
  intro _ _ _ _ _ _ hit
  simp at hit

variable {req : AdmissionRequest} {c : Contents} {p : Admitted}

/-- One successful command can publish a new memo even after changes
    to any sources or dependencies. With the earlier store installed,
    filling the deferred bodies produces precisely the current image. -/
theorem Producer.step (cert : Producer req.toSourceRequest deps c p (Memo.incremental req))
    (prior : Installed c older) (state : Memo.Frozen c)
    (run : Returned (admitSources req.toSourceRequest deps c.previous.toList overlay) u p v) :
    Memo.restore older (Memo.reply req c p) = .ok (image p.product.image) ∧
      ∃ next, read (Memo.lines (publication p.product c (Memo.incremental req))).toArray = .ok next ∧
        Installed next (image p.product.image) :=
  ⟨Memo.reply_restored run (cert.reuses state run prior),cert.issued state run⟩

theorem Producer.reference (cert : Producer req.toSourceRequest deps c p (Memo.incremental req))
    (seen : Memo.Inputs input req deps c u t)
    (run : Returned (admitSources req.toSourceRequest deps c.previous.toList) t p v)
    (earlier : Installed c (image previous)) (fuel : Nat) :
    (Memo.restore (image previous) (Memo.reply req c p) >>= fun next => invokeReference (next :: deps) root ins ranges fuel bytes) =
      invokeReference (p.product.image :: deps) root ins ranges fuel bytes :=
  Memo.reference previous seen.serialized run
    ((Memo.reusable_iff ..).mpr (cert.reuses (frozen seen) run earlier)) fuel

/-- In two consecutive invocations the old memo must be the one
    submitted to the second reader. File paths, request identities,
    source texts, dependencies, overlays and both sets of issued rows
    may differ. Each receipt is checked against its own producer. -/
theorem after_edit {r : SourceRequest} {before : Admitted} {seed : Contents} (prev : Producer r inputs seed before inc)
    (issued_ : Returned (admitSources r inputs seed.previous.toList overlay) first before last) (initial : Memo.Frozen seed)
    (opened : read (Memo.lines (publication before.product seed inc)).toArray = .ok c)
    (current : Producer req.toSourceRequest deps c p (Memo.incremental req))
    (run : Returned (admitSources req.toSourceRequest deps c.previous.toList nextOverlay) start p stop) :
    Memo.restore (image before.product.image) (Memo.reply req c p) = .ok (image p.product.image) := by
  obtain ⟨_,s,installed⟩ := prev.issued initial issued_
  cases Except.ok.inj (s.symm.trans opened)
  exact (current.step installed (Memo.loaded opened).1 run).1

end ViveProofs.Packages.Codec.Recovery
