-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed
import ViveProofs.Divergence
import ViveProofs.Divergence.Stuck
import ViveProofs.Framed.Names
import ViveProofs.Framed.Origin
import ViveProofs.Surface

/-! The file and package readers link each selected logical definition
    to its defining snapshot. Text-backed bodies carry the physical
    header and its indented span. A mixed module supplies the block at
    the declaration's recorded site. The lexical reader interprets
    those tokens independently of Surface.Frame.elaborate, using the
    declared places, expression parser and Core primitive resolver. -/
namespace ViveProofs.Framed

open Vive.Compiler.Correspondence

/-- Independent framed meanings can replace every such worker at once.
    The remaining workers retain their mixed-program meanings, so a
    recursive call through either syntax uses the same interpretation. -/
theorem trace_iff {v : Selection.Validation src linked graph named root} {c : Whole.Certificate catalog v}
    (cert : Vive.Compiler.Correspondence.Framed.Certificate c) :
    Surface.Traces cert.meaning root policy oracle args m initial trace after final ↔
      Surface.Traces graph root policy oracle args m initial trace after final :=
  Surface.aligned_iff cert.forward cert.backward v.local_

open Vive.Core Reference Reference.Machine

/-- An infinite lexical run exists exactly when the selected worker admits one. -/
theorem diverges_iff {v : Selection.Validation src linked graph named root}
    {whole : Whole.Certificate catalog v} (cert : Vive.Compiler.Correspondence.Framed.Certificate whole)
    (source : cert.meaning.findProc? root = some a) (selected : graph.findProc? root = some b) :
    Divergence.Diverges cert.meaning policy oracle ⟨frame a args,[],m,h⟩ ↔
      Divergence.Diverges graph policy oracle ⟨frame b args,[],m,h⟩ :=
  Divergence.aligned_iff cert.forward cert.backward v.local_ source selected

/-- Finite blocked executions preserve the full action trace, pending operation,
    slots, saved callers, memory and provider state. -/
theorem blockedTrace_iff {v : Selection.Validation src linked graph named root}
    {whole : Whole.Certificate catalog v} (cert : Vive.Compiler.Correspondence.Framed.Certificate whole)
    (source : cert.meaning.findProc? root = some a) (selected : graph.findProc? root = some b) :
    Divergence.BlockedTrace cert.meaning policy oracle (.next (frame a args) [] m) host trace after final pending ↔
      Divergence.BlockedTrace graph policy oracle (.next (frame b args) [] m) host trace after final pending :=
  Divergence.aligned_blocked_iff cert.forward cert.backward v.local_ source selected

/-- Blocking is possible under the same initial state and provider relation. -/
theorem canBlock_iff {v : Selection.Validation src linked graph named root}
    {whole : Whole.Certificate catalog v} (cert : Vive.Compiler.Correspondence.Framed.Certificate whole)
    (source : cert.meaning.findProc? root = some a) (selected : graph.findProc? root = some b) :
    Divergence.CanBlock cert.meaning policy oracle (frame a args) [] m host ↔
      Divergence.CanBlock graph policy oracle (frame b args) [] m host :=
  Divergence.aligned_canBlock_iff cert.forward cert.backward v.local_ source selected

structure FileCertificate (files : Vive.Source.Files) (root : String) where
  translation : Surface.Translation files root
  program : Vive.Compiler.Correspondence.Framed.Certificate translation.selected.whole

def certifyFile (files : Vive.Source.Files) (root : String) : Vive.Core.Result (FileCertificate files root) := do
  let t ← Surface.certify files root
  return ⟨t, ← Vive.Compiler.Correspondence.Framed.certify t.selected.whole⟩

end ViveProofs.Framed
