-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Logical.Dispatch
import ViveProofs.Parser.Layout.Retained.Packages

/-! The retained catalog and the forward source loader agree on a
    physical header's full indented span, including its separating
    LF. In matching lexical scope the loader lowers exactly the
    located tokens carried by the selected worker. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Surface.Package (FramedText)
open Vive.Source.Rows (Row all indented)
open Vive.Source.Bodies (Context State Step directive)
open Vive.Compiler.Correspondence.LogicalSource (Header row?)
open Vive.Surface
open CoreSyntax.Logical (headerAt)

structure AuthoredAt (capturedText : FramedText) (file : String) (tables : Frame.Family.Scope)
    (row : Row) (h : Header) (body : Frame.Body) : Prop where
  header : capturedText.headers[row.number]? = some h
  indexed : row? (all capturedText.text) row.number = some row
  ordinary : ¬h.instructions ∧ h.declaration.words.head? ≠ some "extern"
  extent : CoreSyntax.Logical.Capture capturedText.text (row.through h.trailing) (indented (row.through h.trailing)).1 (indented (row.through h.trailing)).2
  parsed : Body h file (indented (row.through h.trailing)).1 ((row.through h.trailing).number+1) tables capturedText.sites body.tokens
  ambientExits : h.exits (ambient capturedText.text capturedText.sites row.number) (prefixAt file capturedText.text row.number) = body.logical

theorem Captured.authored (capture : Captured capturedText file proc codes resolve s) :
    ∃ row h, AuthoredAt capturedText file (h.collections (codes h) s.environment.shapes (headerTypes capturedText h) s.environment.calls.contains) row h s.body := by
  obtain ⟨line,h,owner,stored,at_,route⟩ := capture
  obtain ⟨row,key,number,span,parsed⟩ := at_.source
  have body : s.body = owner.body := route.body
  refine ⟨row,h,by rwa [number],by rwa [number],at_.ordinary,span,?_,?_⟩
  · have env : s.environment = owner.environment := route.environment
    rw [body,env]; exact parsed
  · rw [number,body]; exact at_.ambientExits

theorem AuthoredAt.present (source : AuthoredAt capturedText file codes row h body)
    (matches_ : ctx.headers = capturedText.headers) : headerAt ctx row = h := by
  simp [CoreSyntax.Logical.headerAt,matches_,Std.HashMap.getElem!_eq_get!_getElem?,source.header]

/-- Elaborate a procedure using its catalog tokens and the lexical
    surroundings of the forward pass. -/
def run (ctx : Context) (s : State) (row : Row) (h : Header) (body : Frame.Body) : Step := do
  let exits := h.exits h.arithmetic h.qualifier
  let ds ← Frame.lower ctx.path ctx.file h.declaration {body with logical := exits} s.blocks.shapes (Frame.Logical.bodyCalls ctx.calls ctx.sites)
    (groups h s.blocks.framePlaces) h.headers.defaults.forBody ctx.tables (Frame.Logical.CodeScope.forHeader ctx.codes ctx.calls.nominals (Frame.Logical.bodyCalls ctx.calls ctx.sites) h)
  return (s.appendFrame ds,row.after.extent (indented (row.through h.trailing)).2)

theorem AuthoredAt.forward (source : AuthoredAt capturedText ctx.path (h.collections (Frame.Logical.CodeScope.forHeader ctx.codes ctx.calls.nominals (Frame.Logical.bodyCalls ctx.calls ctx.sites) h) s.blocks.shapes ctx.calls.nominals ctx.calls.contains) row h body)
    (sites : ctx.sites = capturedText.sites) (selected : CoreSyntax.Logical.headerAt ctx row = h) :
    ctx.logical row s (headerAt ctx row) = run ctx s row h body := by
  have parsed := (body_iff h).mpr source.parsed
  unfold Context.logical
  rw [selected]
  simp only [beq_iff_eq,source.ordinary.1,source.ordinary.2,Bool.false_eq_true,if_false,pure_bind]
  cases eq : indented (row.through h.trailing) with
  | mk text stop =>
    rw [eq,sites] at parsed
    simp only [Frame.Logical.lower,sites,parsed,run,eq,groups,bind_assoc]
    rfl

theorem AuthoredAt.step (source : AuthoredAt capturedText ctx.path (h.collections (Frame.Logical.CodeScope.forHeader ctx.codes ctx.calls.nominals (Frame.Logical.bodyCalls ctx.calls ctx.sites) h) s.blocks.shapes ctx.calls.nominals ctx.calls.contains) row h body)
    (headers : ctx.headers = capturedText.headers) (sites : ctx.sites = capturedText.sites)
    (chosen : directive ctx.headers ctx.interfaces row s.blocks.current = some (.logical head)) :
    ctx.step row s = run ctx s row h body := by
  simp only [Context.step,chosen,←CoreSyntax.Logical.header_selected chosen]
  exact source.forward sites (source.present headers)

/-- When the ambient directives agree, the forward pass consumes
    both the token stream and the exit metadata of the retained body. -/
theorem AuthoredAt.lower {ctx : Context} {s : State} (source : AuthoredAt capturedText ctx.path (h.collections (Frame.Logical.CodeScope.forHeader ctx.codes ctx.calls.nominals (Frame.Logical.bodyCalls ctx.calls ctx.sites) h) s.blocks.shapes ctx.calls.nominals ctx.calls.contains) row h body)
    (headers : ctx.headers = capturedText.headers) (sites : ctx.sites = capturedText.sites)
    (chosen : directive ctx.headers ctx.interfaces row s.blocks.current = some (.logical head))
    (mode : h.arithmetic = ambient capturedText.text capturedText.sites row.number)
    (ns : h.qualifier = prefixAt ctx.path capturedText.text row.number) :
    ctx.step row s = (do
      let ds ← Frame.lower ctx.path ctx.file h.declaration body s.blocks.shapes (Frame.Logical.bodyCalls ctx.calls ctx.sites)
        (groups h s.blocks.framePlaces) h.headers.defaults.forBody ctx.tables (Frame.Logical.CodeScope.forHeader ctx.codes ctx.calls.nominals (Frame.Logical.bodyCalls ctx.calls ctx.sites) h)
      return (s.appendFrame ds,row.after.extent (indented (row.through h.trailing)).2)) := by
  rw [source.step headers sites chosen,run,mode,ns,source.ambientExits]

end ViveProofs.Parser.Layout.Retained
