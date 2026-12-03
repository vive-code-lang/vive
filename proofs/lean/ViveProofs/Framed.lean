-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed
import ViveProofs.Surface

/-! A framed source query starts at the preserved tokens after layout,
    the declared places and the visible signatures of the owning file.
    The compiler-side reader evaluates these inputs independently of
    Surface.Frame.elaborate. Shared inputs include tokenization, layout,
    expression parsing, Core primitive resolution and selected types. -/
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

structure FileCertificate (files : Vive.Source.Files) (root : String) where
  translation : Surface.Translation files root
  program : Vive.Compiler.Correspondence.Framed.Certificate translation.selected.whole

def certifyFile (files : Vive.Source.Files) (root : String) : Vive.Core.Result (FileCertificate files root) := do
  let t ← Surface.certify files root
  return ⟨t, ← Vive.Compiler.Correspondence.Framed.certify t.selected.whole⟩

end ViveProofs.Framed
