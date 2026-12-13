-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Frame

/-! Whole-file parsing in the physical Core format. Header discovery
    and all body routes operate on the same indexed document, with
    family expansion and remapping at the specified boundaries. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source (parseCore needsFrameImports standaloneFrame FrameSource FrameInterface Module)
open Headers (Bound Prepared frameHeaders_iff prepareFrame_iff)
open Header (bind_iff)

def Seed (text : String) (file : Option String) (imports : FrameInterface) (p : FrameSource) :=
  if needsFrameImports text then
    ∃ raw, Prepared text file imports.templates false {inputs? := imports.inputs?} raw imports.codes ∧
      raw.inferResults file imports = .ok p
  else p = {}

theorem Seed.ready (h : Seed text file imports p) : Ready text p := by
  unfold Seed at h
  split at h
  · obtain ⟨raw,read,solved⟩ := h
    have aligned := read.ready
    unfold FrameSource.inferResults at solved
    split at solved
    · cases solved; exact aligned
    simp only [pure_bind] at solved
    obtain ⟨⟨_,_⟩,_,done⟩ := Vive.Core.Result.bind_ok solved
    cases done
    exact aligned
  · subst p; exact Aligned.empty text

def Complete (text : String) (file : Option String) (imports : FrameInterface) (m : Module) :=
  ∃ p, Seed text file imports p ∧ FromPrepared text file imports p m

private theorem dispatch (text : String) (file : Option String) (imports : FrameInterface) :
    parseCore text file imports = (standaloneFrame text file imports >>= fun p =>
      parseCore text file imports (some p)) := by simp only [parseCore,pure_bind]

private theorem seeded (text : String) (file : Option String) (imports : FrameInterface) :
    standaloneFrame text file imports = .ok p ↔ Seed text file imports p := by
  unfold Seed standaloneFrame
  by_cases frame : needsFrameImports text
  · simp only [frame,if_true,pure_bind,bind_iff,prepareFrame_iff]
  · simp [frame,pure,Except.pure,eq_comm]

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

/-- Every standalone source uses these same header and body walks. -/
theorem parse_complete (text : String) :
    Vive.Source.parse text file = .ok m ↔
      ∃ input, Vive.Source.Comments.read (file.getD "<source>") text = .ok input ∧ Complete input file {} m := by
  rw [Vive.Source.parse,bind_iff]
  simp only [parseCore_complete]

end ViveProofs.CoreSyntax.File
