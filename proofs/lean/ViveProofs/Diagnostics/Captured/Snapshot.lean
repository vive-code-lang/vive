-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module
import ViveProofs.Diagnostics.Captured.Binding
import ViveProofs.CoreSyntax.Linked.Authority
import ViveProofs.CoreSyntax.Linked.LibraryOrigin

/-! Physical rows of snapshots restored against their full import environment. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source (Files Texts FrameSource)

def snapshot (texts : Texts) (deps : Std.HashMap String (List String)) : Files := {texts,dependencies := deps}

def standalone (texts : Texts) := ∀ path text, (path,text) ∈ texts → CoreSyntax.File.standalone text

private theorem restored_paths (all : standalone texts) (done : (snapshot texts deps).bindFrameImports = .ok out) :
    out.names = ∅ ∧ out.texts = texts ∧ Textual.all out := by
  obtain ⟨linked,named,scope,eq,_⟩ := bound_scope done
  change Except.ok (snapshot texts deps) = Except.ok linked at named
  cases Except.ok.inj named
  change out.texts = texts at eq
  refine ⟨scope,eq,?_⟩
  intro key text mem
  rw [eq] at mem
  have direct : native texts key := fun t hit => (Bool.and_eq_true_iff.mp (all _ t hit)).2
  exact binding_preserves (start := snapshot texts deps) direct ⟨by simp [snapshot],by simp [snapshot]⟩
    (by simp [snapshot,CoreSyntax.File.Original.none]) (all _ _ mem) done

/-- Restoring a physical Core snapshot populates nominal scopes from
    its own texts. The parsed bodies retain those physical rows. -/
theorem restored (all : standalone texts) (done : (snapshot texts deps).bindFrameImports = .ok out) :
    out.texts = texts ∧ Textual.all out := (restored_paths all done).2

/-- A restored physical snapshot supplies the lexical preconditions
    for every source worker's frame visibility at admission. -/
theorem restored_visibility {checked : Vive.Core.Checked} (all : standalone texts) (read : (snapshot texts deps).bindFrameImports = .ok out)
    (done : Vive.Compiler.fromFiles out configure = .ok checked) :
    CoreSyntax.Linked.Admission out (fun _ _ => True) configure checked :=
  CoreSyntax.Linked.admission done (fun path text mem _ => (restored all read).2 path text mem)

/-- In a restored physical snapshot the defining source text supplies
    a word field and an explicit exposure for each spellable foreign
    branded argument in the frontend program. -/
theorem restored_grants {checked : Vive.Core.Checked} (all : standalone texts) (read : (snapshot texts deps).bindFrameImports = .ok out)
    (done : Vive.Compiler.fromFiles out configure = .ok checked) :
    CoreSyntax.Linked.Authority out configure checked :=
  CoreSyntax.Linked.fromFiles_grants (restored all read).2 done

/-- Every physical worker in the restored frontend program receives
    precisely the protocol states and endpoints in its source clauses. -/
theorem restored_protocols {checked : Vive.Core.Checked} (all : standalone texts) (read : (snapshot texts deps).bindFrameImports = .ok out)
    (done : Vive.Compiler.fromFiles out configure = .ok checked) :
    CoreSyntax.Protocol.Admission out (fun _ _ => True) configure checked :=
  CoreSyntax.Protocol.admit done (fun path text mem _ => (restored all read).2 path text mem)

/-- Each library in the worker's own scope has a literal two-word
    import in its original file. Combined with `AuthoredWorker.imported`
    this covers every grant received or issued on a worker boundary. -/
theorem restored_library (all : standalone texts) (read : (snapshot texts deps).bindFrameImports = .ok out)
    (source : (path,text) ∈ texts) (unit : out.moduleAt path text = .ok m)
    (worker : CoreSyntax.Linked.AuthoredWorker ms v m d p) (use_ : lib ∈ p.imports) :
    CoreSyntax.Linked.Libraries.At text ["import",lib.name] := by
  obtain ⟨names,eq,format⟩ := restored_paths all read
  rw [←eq] at source
  exact CoreSyntax.Linked.Libraries.unqualified (format _ _ source) unit (by simp [names]) worker.libraries use_

end ViveProofs.Diagnostics.Captured
