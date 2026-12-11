-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Reader
import ViveProofs.CoreSyntax.File.Bodies
import ViveProofs.CoreSyntax.File.Index

/-! The physical file path in the public Core reader. The source
    selects this path when the declaration pass needs no logical
    headers or mixed-language directives. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)
open Header (bind_iff)

/-- Check for directives both at top level and inside a procedure. -/
def physical (slice : Substring) :=
  (Bodies.directive {} {} ⟨0,slice⟩ none true).isNone && !(Bodies.logicalHead slice || Braced.starts slice || AssemblyText.header slice)

def direct (source : String) := !needsFrameImports source && !Rows.any source (!physical ·)

def Original (p : Option FrameSource) :=
  let frame := p.getD {}
  frame.expansion = none ∧ frame.localNames.aliases = #[] ∧ ∀ n : Nat, frame.interfaces[n]? = none

theorem Original.none : Original none := ⟨rfl,rfl,by simp⟩

private theorem simple (at_ : physical (r : Row).slice) (clear : ctx.interfaces[r.number]? = none) : Local ctx r := by
  simp only [physical,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at at_
  obtain ⟨normal,body⟩ := at_
  obtain ⟨body,instructions⟩ := Bool.or_eq_false_iff.mp body
  obtain ⟨logical,body⟩ := Bool.or_eq_false_iff.mp body
  intro cur
  cases cur with
  | none =>
    cases found : Vive.Surface.Lexer.noteRows? r.slice with
    | some _ => simp [Vive.Source.Bodies.directive,found,Id.run] at normal
    | none => cases ctx.surfaceNotes <;> simpa [Vive.Source.Bodies.directive,logical,clear,found] using normal
  | some d => simp [Vive.Source.Bodies.directive,body,instructions,clear,Id.run]

def scope (file : Option String) (imports : FrameInterface) (prep : Option FrameSource) :=
  bodyContext file imports (prep.getD {}) false

/-- Resolve selections in the prepared local and imported type scope. -/
def initialShapes (imports : FrameInterface) (p : FrameSource) :=
  imports.shapes.withChildNames ((imports.includeProvider p.localScope).calls.childNames p.scope.calls)

/-- Indexing receiver methods leaves the type scope of a child projection unchanged. -/
theorem contextShapes (file imports prepared retain) :
    (bodyContext file imports prepared retain).initialShapes imports prepared = initialShapes imports prepared := by
  simp only [initialShapes,Vive.Source.Bodies.Context.initialShapes,bodyContext,
    Vive.Surface.Frame.Callables.childNames,Vive.Surface.Frame.Callables.indexProviders]

private theorem same_rows (h : direct source) (frame : Original prep) (doc : Document source rows stop) :
    Plain (scope file imports prep) rows := by
  have no : Vive.Source.Rows.any source (!physical ·) = false := by simpa using (Bool.and_eq_true_iff.mp h).2
  intro r mem
  have empty : (scope file imports prep).sites = #[] := by simp [scope,bodyContext,frame.1]
  refine ⟨?_, (requirePlain_iff ..).mpr (by simp [empty])⟩
  apply simple (clear := frame.2.2 _)
  cases e : physical r.slice
  · have bad : Vive.Source.Rows.any source (!physical ·) := doc.any_iff.mpr ⟨_,mem,by simp [e]⟩
    rw [no] at bad
    cases bad
  · rfl

theorem parseCore_plain (h : direct text) (frame : Original prep) (input : Document text rows stop) :
    parseCore text file imports prep = .ok m ↔
      ∃ b, Read (Block (scope file imports prep)) rows (initial file (initialShapes imports (prep.getD {}))) b ∧
        b.current = none ∧ b.result = m := by
  have absent : needsFrameImports text = false := by simpa using (Bool.and_eq_true_iff.mp h).1
  let ctx := scope file imports prep
  have local_ := same_rows (file := file) (imports := imports) h frame input
  have plain : parseCore text file imports prep = Prod.fst <$> ctx.read text (initialShapes imports (prep.getD {})) := by
    have unexpanded := frame.1
    have empty : (prep.getD {}).checkNames imports = pure () := by
      simp [Vive.Source.FrameSource.checkNames,Vive.Source.LocalNames.Scope.check,frame.2.1]
    cases prep <;> simp only [Option.getD] at unexpanded empty
    all_goals simp only [parseCore,absent,Bool.false_eq_true,if_false,pure_bind,unexpanded,
      Vive.Source.coreBodies,ctx,scope,Option.getD,empty,contextShapes]
  rw [plain]
  change (do let pair ← ctx.read text (initialShapes imports (prep.getD {})); return pair.1) = .ok m ↔ _
  rw [bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,done,eq⟩
    cases eq
    obtain ⟨b,read,closed,result,_⟩ := (read_iff input local_).mp done
    exact ⟨b,read,closed,result⟩
  · rintro ⟨b,rows_,closed,result⟩
    exact ⟨(m,{}),(read_iff input local_).mpr ⟨b,rows_,closed,result,rfl⟩,rfl⟩


theorem parseCore_iff (h : direct text) (input : Document text rows stop) :
    parseCore text file imports = .ok m ↔
      ∃ b, Read (Block (bodyContext file imports {} false)) rows (initial file (initialShapes imports {})) b ∧
        b.current = none ∧ b.result = m :=
  parseCore_plain h Original.none input

theorem empty_names (file : Option String) : (bodyContext file {} {} false).calls.nominals = {} := by rfl

end ViveProofs.CoreSyntax.File
