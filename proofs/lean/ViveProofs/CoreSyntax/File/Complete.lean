-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Frame

/-! Whole-file parsing in the physical Core format. Header discovery
    and all body routes operate on the same indexed document, with
    family expansion and remapping at the specified boundaries. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source (parseCore needsFrameImports frameHeaders prepareFrame embeddedBodies FrameSource FrameInterface Module)
open Headers (Bound Prepared frameHeaders_iff prepareFrame_iff)
open Header (bind_iff)

def Seed (text : String) (file : Option String) (imports : FrameInterface) (p : FrameSource) :=
  if needsFrameImports text then Prepared text file (imports.bodyTemplates text file) false {inputs? := imports.inputs?} p imports.codes else p = {}

theorem Seed.ready (h : Seed text file imports p) : Ready text p := by
  unfold Seed at h
  split at h
  · exact h.ready
  · subst p; exact Aligned.empty text

def Complete (text : String) (file : Option String) (imports : FrameInterface) (m : Module) :=
  ∃ p, Seed text file imports p ∧ FromPrepared text file imports p m

private theorem dispatch (text : String) (file : Option String) (imports : FrameInterface) :
    parseCore text file imports =
      ((if needsFrameImports text then prepareFrame text file (imports.bodyTemplates text file) (bindings := {inputs? := imports.inputs?}) (codes := imports.codes) else pure {}) >>= fun p =>
        parseCore text file imports (some p)) := by
  simp only [parseCore,pure_bind]
  split <;> rfl

private theorem seeded (text : String) (file : Option String) (imports : FrameInterface) :
    (if needsFrameImports text then prepareFrame text file (imports.bodyTemplates text file) (bindings := {inputs? := imports.inputs?}) (codes := imports.codes) else pure {}) = .ok p ↔
      Seed text file imports p := by
  unfold Seed
  split
  · exact prepareFrame_iff
  · simp [pure,Except.pure,eq_comm]

/-- The public Core reader agrees with the physical header and body
    walks on every input. A source with no frame directives starts
    with the empty lexical frame. -/
theorem parseCore_complete (text : String) : parseCore text file imports = .ok m ↔ Complete text file imports m := by
  rw [dispatch,bind_iff]
  simp only [seeded,Complete]
  constructor
  · rintro ⟨p,seed,run⟩
    exact ⟨p,seed,(prepared_iff seed.ready).mp run⟩
  · rintro ⟨p,seed,w⟩
    exact ⟨p,seed,(prepared_iff seed.ready).mpr w⟩

/-- The source-format dispatcher chose the physical reader. -/
theorem parse_complete (physical : Vive.Surface.Frame.isModule text = false) (raw : Vive.Source.isSurface text = false) :
    Vive.Source.parse text file = .ok m ↔ Complete text file {} m := by
  simpa [Vive.Source.parse,physical,raw] using (parseCore_complete (file := file) (imports := {}) (m := m) text)

/-- Capturing braced bodies directly from an unexpanded text uses
    the imported names for header resolution and retains the body
    tokens alongside their original positions. -/
theorem embeddedBodies_iff (text file : String) (scope : FrameInterface) :
    embeddedBodies text file scope = .ok (m,saved) ↔
      ∃ p, Bound text (some file) false ⟨scope.calls.nominals,scope.inputs?⟩ id p scope.codes ∧ Mixed text (some file) scope p true m saved := by
  simp only [embeddedBodies,bind_iff,frameHeaders_iff]
  constructor
  · rintro ⟨p,h,body⟩
    exact ⟨p,h,(coreBodies_iff h.recorded.aligned).mp body⟩
  · rintro ⟨p,h,body⟩
    exact ⟨p,h,(coreBodies_iff h.recorded.aligned).mpr body⟩

end ViveProofs.CoreSyntax.File
