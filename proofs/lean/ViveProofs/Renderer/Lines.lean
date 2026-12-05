-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Definition

/-! Inclusion of individual statements in the rendered C source.
    Text emitted as one line also survives an attached location. -/
namespace ViveProofs.Renderer.Lines
open Vive.C (Statement)
open Vive.C.Statement (write targets renderLines)
open Diagnostics.Debug.Definition (Includes)
open Diagnostics.Debug.Rendering (extend)

private theorem rows (uses : Statement.Targets) (xs : List Statement) (src acc : String)
    (keep : Includes src acc ∨ ∃ row ∈ xs, Includes src (write uses .always "" "" row)) :
    Includes src (xs.foldl (fun out line => write uses .always "" (out ++ "\n") line) acc) := by
  induction xs generalizing acc with
  | nil => simpa using keep
  | cons x tail ih =>
    rw [List.foldl_cons]
    apply ih
    rw [extend x]
    rcases keep with prev | ⟨line,member,here⟩
    · exact .inl ((prev.after _).after _)
    rcases List.mem_cons.mp member with rfl | after
    · exact .inl (here.before _)
    · exact .inr ⟨line,after,here⟩

/-- Each statement retains its complete text under the same target
    table used for the containing statement list. -/
theorem statement (h : s ∈ lines) : Includes (write (targets lines) .always "" "" s) (renderLines lines) := by
  cases lines with
  | nil => contradiction
  | cons first rest =>
    apply rows
    rcases List.mem_cons.mp h with rfl | later
    · exact .inl (Includes.refl _)
    · exact .inr ⟨s,later,Includes.refl _⟩

theorem text (h : Statement.text line ∈ lines) : Includes line (renderLines lines) := by
  simpa [write,Statement.continueAt] using statement h

theorem located (h : Statement.located marker (.text line) ∈ lines) (clean : line.contains '\n' = false) :
    Includes line (renderLines lines) := by
  have outer := statement h
  simp [write,Statement.continueAt,clean] at outer
  exact ((Includes.refl line).before _).trans outer

/-- Source locations are repeated at line breaks inside a statement. -/
def preludeText (e : Vive.Core.Native.Emitter) (line : String) : String :=
  if e.debugInfo.isNone then line else Statement.continueAt (e.directive e.proc.decl.location) line

theorem prelude_text (e : Vive.Core.Native.Emitter) {prelude : List Statement} (h : Statement.text line ∈ prelude) :
    Includes (preludeText e line) (e.sourceFunction decl prelude body exits) := by
  unfold preludeText Vive.Core.Native.Emitter.sourceFunction
  split
  · have plain := text (line := line) (lines := prelude ++ body ++ exits) (by simp [h])
    exact (plain.before _).after _
  · let site := e.directive e.proc.decl.location
    let lines := prelude.map (.located site ·) ++ body ++ exits.map (.located site ·)
    have mark : Statement.located site (.text line) ∈ lines := by
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩))
    have outer := statement mark
    simp [write] at outer
    have kept := ((Includes.refl (Statement.continueAt site line)).before _).trans outer
    exact ((((kept.before _).after _).after _).after _).after _

/-- An individual prelude line appears in the actual emitted function
    under either choice of source location output. -/
theorem prelude (e : Vive.Core.Native.Emitter) {prelude : List Statement} (h : Statement.text line ∈ prelude)
    (clean : line.contains '\n' = false) :
    Includes line (e.sourceFunction decl prelude body exits) := by
  simpa [preludeText,Statement.continueAt,clean] using
    prelude_text (decl := decl) (body := body) (exits := exits) e h

end ViveProofs.Renderer.Lines
