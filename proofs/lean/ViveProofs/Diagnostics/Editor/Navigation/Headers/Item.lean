-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Procedure
import ViveProofs.Inference.Origins.Package.Read

/-! Each parsed declaration name is a real lexer token or the normalized name of the underlying braced procedure. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token Decl Site)
open Parser (token)
open Parser.Declarations (Item completeBodies)
open Inference.Origins.Tokens (Input Present)

def framed (d : Decl) := d.value matches .function {body := .framed ..,..}

inductive Known (ts : Array Token) (d : Decl) : Prop
  | literal (at_ : d.name ∈ real ts.toList)
  | braced {raw : Vive.Surface.Frame.Declaration} (kind : framed d) (stream : s.tokens = ts) (source : Parser.Frames.Procedure file s raw t)
      (site : d.name = (Site.atPosition raw.header.number raw.header.column).token raw.procedure.name)

private theorem present (h : Present ts t) : t ∈ real ts.toList := by
  apply List.mem_filter.mpr
  have no : t.text ≠ "<eof>" := by
    intro end_
    have valid := h.2
    rw [end_,show Vive.Surface.validName "<eof>" = false by decide] at valid
    cases valid
  exact ⟨h.1,by simpa using no⟩

theorem identified (read : Item completeBodies file role s d t) (ctx : Input ts s) : Known ts d := by
  obtain ⟨visible,body⟩ := read
  have here := ctx.next visible.span
  cases body with
  | nominal _ named _ => exact .literal (present (here.step.named named))
  | callable _ named _ => exact .literal (present (here.named named))
  | projection _ read =>
    cases read with
    | group key =>
      apply Known.literal
      apply List.mem_filter.mpr
      exact ⟨here.member,by change ((token _).text != "<eof>") = true; rw [key];decide⟩
  | implementation _ read =>
    cases read with
    | defined _ n => cases n with | token named => exact .literal (present (here.step.named named))
  | frame _ frame =>
    cases frame with
    | parsed proc => exact .braced rfl here.tokens proc rfl

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
