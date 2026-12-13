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

/-- Restoring a physical Core snapshot populates nominal scopes from
    its own texts. The parsed bodies retain those physical rows. -/
theorem restored (all : standalone texts) (done : (snapshot texts deps).bindFrameImports = .ok out) :
    out.texts = texts ∧ Textual.all out := by
  have eq := bound done
  refine ⟨eq,?_⟩
  intro key text mem
  rw [eq] at mem
  exact binding_preserves (start := snapshot texts deps) (all key)
    (by simp [snapshot,CoreSyntax.File.Original.none]) (all _ _ mem) done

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

/-- A library available to a worker in a physical file has an indexed
    import or group selection in that file. The installed lexical names
    resolve an alias to the same library. Other files may use templates. -/
theorem restored_library (physical : PhysicalKey texts path) (read : (snapshot texts deps).bindFrameImports = .ok out)
    (source : (path,text) ∈ texts) (unit : out.moduleAt path text = .ok m)
    (worker : CoreSyntax.Linked.AuthoredWorker ms v m d p) (use_ : lib ∈ p.imports) :
    ∃ ws, CoreSyntax.File.Immediate.ImportAt text path ws ∧ CoreSyntax.Linked.Libraries.Reference out.names[path]? lib ws := by
  have fmt := binding_unexpanded (start := snapshot texts deps) physical
    (by simp [snapshot,CoreSyntax.File.Original.none]) source Parser.Family.Lines.Projection.init read
  exact CoreSyntax.Linked.Libraries.authored fmt unit worker.libraries use_

end ViveProofs.Diagnostics.Captured
