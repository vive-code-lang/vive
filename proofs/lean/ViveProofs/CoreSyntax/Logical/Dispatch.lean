-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Bodies
import ViveProofs.CoreSyntax.Logical.Capture
import ViveProofs.CoreSyntax.File.Through
import ViveProofs.Parser.Layout.Origin

/-! Composition of source grouping and logical layout. For a
    prepared logical header, the captured physical body supplies
    the tokens and sites passed to frame elaboration. -/
namespace ViveProofs.CoreSyntax.Logical
open Vive.Source (Declaration)
open Vive.Source.Rows (Row Extent indented)
open Vive.Source.Bodies (Context State)
open Vive.Surface
open ViveProofs.Parser
open CoreSyntax.Header (bind_iff)

def headerAt (ctx : Context) (r : Row) := ctx.headers[r.number]!

/-- A logical route carries the header registered at this exact source row. -/
theorem registered (hit : Vive.Source.Bodies.directive headers prepared r cur = some (.logical head)) :
    headers[r.number]? = some head := by
  unfold Vive.Source.Bodies.directive at hit
  cases cur <;> simp only [Id.run,pure_bind] at hit
  all_goals repeat' first | split at hit | cases hit
  all_goals assumption

theorem header_selected (hit : Vive.Source.Bodies.directive (ctx : Context).headers ctx.interfaces r cur = some (.logical head)) : headerAt ctx r = head := by
  simp [headerAt,Std.HashMap.getElem!_eq_get!_getElem?,registered hit]

def last (ctx : Context) (r : Row) := r.through (headerAt ctx r).trailing

def Body (ctx : Context) (s : State) (r : Row) (source : String) (group : Array Declaration) :=
  let h := headerAt ctx r
  let codes := Frame.Logical.CodeScope.forHeader ctx.codes ctx.calls.nominals (Frame.Logical.bodyCalls ctx.calls ctx.sites) h
  ∃ ts, Layout.Body h ctx.path source ((last ctx r).number+1) (h.collections codes s.blocks.shapes ctx.calls.nominals ctx.calls.contains) ctx.sites ts ∧
    Frame.lower ctx.path ctx.file h.declaration ⟨ts,h.exits⟩ s.blocks.shapes (Frame.Logical.bodyCalls ctx.calls ctx.sites)
      (Layout.groups h s.blocks.framePlaces) h.headers.defaults.forBody ctx.tables codes = .ok group

def Lowered (ctx : Context) (s : State) (text : String) (row : Row) (t : State) (skip : Extent) :=
  ∃ code stop group, Capture text (last ctx row) code stop ∧ Body ctx s row code group ∧
    t = s.appendFrame group ∧ row.after.advance skip = stop

def UsesBody (ctx : Context) (r : Row) :=
  ¬(headerAt ctx r).instructions ∧ (headerAt ctx r).declaration.words.head? ≠ some "extern"

private theorem apply_body (ctx : Context) (s : State) (r : Row)
    (ordinary : UsesBody ctx r) (h : indented (last ctx r) = (code,stop)) :
    ctx.logical r s (headerAt ctx r) = .ok (t,skip) ↔ ∃ group, Body ctx s r code group ∧ s.appendFrame group = t ∧ r.after.extent stop = skip := by
  simp only [Body,UsesBody,last,headerAt] at *
  simp only [Context.logical,beq_iff_eq,ordinary.1,ordinary.2,Bool.false_eq_true,if_false,pure_bind,h,bind_iff,Layout.lower_iff,pure,Except.pure,
    Except.ok.injEq,Prod.mk.injEq]
  simp

theorem logical_iff (ctx : Context) (loc : File.Authored text row)
    (ordinary : UsesBody ctx row) :
    ctx.logical row s (headerAt ctx row) = .ok (t,skip) ↔ Lowered ctx s text row t skip := by
  have end_ : File.Authored text (last ctx row) := loc.through _
  constructor
  · intro h
    obtain ⟨code,stop,e⟩ : ∃ a b, indented (last ctx row) = (a,b) := ⟨_,_,rfl⟩
    obtain ⟨group,lower,rfl,rfl⟩ := (apply_body ctx s row ordinary e).mp h
    have span := (indented_iff end_).mp e
    have bounds := File.through_bounds row (headerAt ctx row).trailing
    exact ⟨code,stop,group,span,lower,rfl,File.extent_eq (Nat.le_trans bounds.1 span.bounds.1) (Nat.le_trans bounds.2 span.bounds.2)⟩
  · rintro ⟨code,stop,group,span,lower,rfl,eq⟩
    refine (apply_body ctx s row ordinary ((indented_iff end_).mpr span)).mpr ⟨_,lower,rfl,?_⟩
    rw [←eq]
    cases skip
    simp [Vive.Source.Rows.Cursor.extent,Vive.Source.Rows.Cursor.advance,Nat.add_sub_cancel_left]

theorem step_iff (ctx : Context) (loc : File.Authored text row)
    (selected : Vive.Source.Bodies.directive ctx.headers ctx.interfaces row s.blocks.current = some (.logical head))
    (ordinary : UsesBody ctx row) :
    ctx.step row s = .ok (t,skip) ↔ Lowered ctx s text row t skip := by
  simp only [Context.step,selected,←header_selected selected]
  exact logical_iff ctx loc ordinary

/-- A non-inline body starts its mixed scalar scan on the source
    row following the declaration header. -/
theorem Body.tokens (b : Body ctx s row source group) (indented_ : (headerAt ctx row).expression.isEmpty) :
    let codes := Frame.Logical.CodeScope.forHeader ctx.codes ctx.calls.nominals (Frame.Logical.bodyCalls ctx.calls ctx.sites) (headerAt ctx row)
    ∃ (raw : Array Vive.Surface.Token) (ts : Array Vive.Surface.Token),
      Grammar.Lexer.Scan ctx.path (.atPosition ((last ctx row).number+1) 1) source.toList (.ok raw.toList) ∧
      Layout.Prepared ctx.path (Frame.Logical.bodyTables ((headerAt ctx row).collections codes s.blocks.shapes ctx.calls.nominals ctx.calls.contains) ctx.sites) (Frame.Logical.privateTokens ctx.sites raw) ts (headerAt ctx row) ∧
      Frame.lower ctx.path ctx.file (headerAt ctx row).declaration ⟨ts,(headerAt ctx row).exits⟩ s.blocks.shapes (Frame.Logical.bodyCalls ctx.calls ctx.sites)
          (Layout.groups (headerAt ctx row) s.blocks.framePlaces) (headerAt ctx row).headers.defaults.forBody ctx.tables codes = .ok group := by
  obtain ⟨ts,⟨raw,input,pre⟩,lower⟩ := b
  cases input with
  | physical _ _ scan => exact ⟨_,_,scan,pre,lower⟩
  | inline no => contradiction

end ViveProofs.CoreSyntax.Logical
