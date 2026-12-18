-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Reader
import ViveProofs.CoreSyntax.Import.Row
import ViveProofs.CoreSyntax.File.Continuation
import ViveProofs.CoreSyntax.File.Resume

/-! The transition for each declaration route in a mixed file.
    Logical bodies have a source grammar. The remaining
    directives update the indicated module context. The raw words
    of a physical instruction derive from the Core token grammar. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source (Declaration FileImport)
open Vive.Source.Bodies (Context State directive)
open Vive.Source.Rows (Row Cursor Extent)
open Header (bind_iff)

def PhysicalStep (ctx : Context) (r : Row) (s t : State) :=
  ∃ ws blocks, Words s.blocks.current r ws ∧ Margin s.blocks.current r ws ∧
    ctx.bindOperands r s.blocks (located ctx.file r ws) = .ok blocks ∧
      {s with blocks := blocks.dedent r} = t

def LogicalStep (text : String) (ctx : Context) (r : Row) (s t : State) (skip : Extent) : Prop :=
  let h := Logical.headerAt ctx r
  if h.instructions then
    ctx.requirePlain r.number (r.number+h.trailing) = .ok () ∧ {s with blocks.current := some h.declaration} = t ∧ skip = r.headerSkip h.trailing
  else if h.declaration.words.head? = some "extern" then
    ∃ d, ctx.headerWorker r h.declaration h.callbackTokens h.qualifier = .ok d ∧
      ∃ ds, Vive.Surface.Frame.Interface.elaborate ctx.raw.calls d = .ok ds ∧ s.append ds = t ∧ skip = r.headerSkip h.trailing
  else Logical.Lowered ctx s text r t skip

def Event (text : String) (ctx : Context) (r : Row) (s t : State) (skip : Extent) : Prop :=
  match directive ctx.headers ctx.interfaces r s.blocks.current with
  | none => PhysicalStep ctx r s t ∧ skip = {} ∧ ctx.requirePlain r.number r.number = .ok ()
  | some .continued =>
    ∃ view stop, Continued text r view stop ∧ ctx.requirePlain r.number stop.number = .ok () ∧
      PhysicalStep ctx view s t ∧ skip = r.after.extent stop
  | some (.instructions d) =>
    match Vive.Source.AssemblyText.prepare r.slice with
    | .error _ => False
    | .ok roles =>
      let start := roles.start ctx.file r.number d.body
      let (stop,body) := Vive.Source.AssemblyText.read roles text (Vive.Source.AssemblyText.width r.slice) ctx.file r.after start
      (ctx.assemblyPrefix r ["instructions"] = .ok () ∧ Vive.Source.Bodies.instructionSelector? r = none) ∧ body.size ≠ start.size ∧
        t = {s with blocks.current := some {d with body}} ∧ skip = r.after.extent stop
  | some (.logical _) => LogicalStep text ctx r s t skip
  | some (.interface stop ds) => ds.foldlM (ctx.elaborate r) s = .ok t ∧ skip = r.after.extent stop
  | some .fileGroup =>
    ∃ deps, ¬ctx.sites[r.number-1]?.any (fun site => !site.changes.isEmpty) ∧
      Import.Read FileImport.declaration ctx.path text r deps skip ∧
      s.append (deps.map fun d => {header := ⟨d.line,d.words,ctx.file,1⟩}) = t
  | some .moduleHeader =>
    ∃ name, Import.Read FileImport.moduleDeclaration ctx.path text r name skip ∧ t = s
  | some .metadata => t = s ∧ skip = {}

theorem physical_iff (at_ : Lexed r) (ctx : Context) (s t : State) :
    PhysicalStep ctx r s t ↔ ∃ b, s.blocks.read ctx.calls.nominals ctx.file r (ctx.bindOperands r) =
      .ok b ∧ {s with blocks := b} = t := by
  constructor
  · rintro ⟨ws,b,lex,margin,run,eq⟩
    refine ⟨b.dedent r,?_,eq⟩
    rw [issueRow_iff,(lexed_line (current := s.blocks.current) (file := ctx.file) at_).mpr ⟨_,lex,rfl⟩]
    exact ⟨margin,b,run,rfl⟩
  · rintro ⟨b,run,eq⟩
    obtain ⟨ws,lex,loc⟩ := (lexed_line (current := s.blocks.current) (file := ctx.file) at_).mp rfl
    rw [issueRow_iff,loc] at run
    obtain ⟨margin,mid,put,rfl⟩ := run
    exact ⟨ws,mid,lex,margin,put,eq⟩

private theorem logical_eq (auth : Authored text r) (ctx : Context) :
    ctx.logical r s (Logical.headerAt ctx r) = .ok (t,skip) ↔ LogicalStep text ctx r s t skip := by
  unfold LogicalStep
  dsimp only
  split
  · rename_i assembly
    unfold Logical.headerAt at assembly ⊢
    cases checked : ctx.requirePlain r.number (r.number+ctx.headers[r.number]!.trailing) with
    | error _ => simp [Context.logical,assembly,checked,bind,Except.bind]
    | ok u => cases u; simp [Context.logical,assembly,checked,bind,Except.bind,pure,Except.pure,eq_comm]
  split
  · rename_i other foreign
    unfold Logical.headerAt at other foreign ⊢
    simp [Context.logical,other,foreign,bind_iff,pure,Except.pure,←and_assoc,exists_and_right]
    simp [eq_comm]
  · exact Logical.logical_iff ctx auth ⟨by assumption, by assumption⟩

theorem event_iff (auth : Authored text r) (ctx : Context) :
    ctx.step r s = .ok (t,skip) ↔ Event text ctx r s t skip := by
  simp only [Context.step,State.indexAt_eq,Context.issuedOperands_eq,Event]
  cases route : directive ctx.headers ctx.interfaces r s.blocks.current with
  | none =>
    cases raw : ctx.requirePlain r.number r.number with
    | error _ => simp [raw,bind,Except.bind]
    | ok _ =>
      simp [raw,physical_iff auth.words,bind_iff,pure,Except.pure,←and_assoc,exists_and_right]
      simp [eq_comm]
  | some k =>
    cases k with
    | continued =>
      simp only [bind_iff,Prod.exists,continued_iff auth,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨view,stop,spans,_,plain,blocks,run,eq,rfl⟩
        exact ⟨view,stop,spans,plain,(physical_iff spans.words ..).mpr ⟨blocks,run,eq⟩,rfl⟩
      · rintro ⟨view,stop,spans,plain,step,rfl⟩
        obtain ⟨blocks,run,eq⟩ := (physical_iff spans.words ..).mp step
        exact ⟨view,stop,spans,(),plain,blocks,run,eq,rfl⟩
    | instructions d =>
      simp only [Context.instructions,auth.source]
      cases ctx.assemblyPrefix r ["instructions"]
      · cases Vive.Source.AssemblyText.prepare r.slice <;> simp [bind,Except.bind]
      simp only [Except.ok.injEq,true_and]
      cases Vive.Source.AssemblyText.prepare r.slice with
      | error e => simp [Vive.Surface.failAt,bind,Except.bind]
      | ok roles =>
        simp only [pure_bind]
        generalize Vive.Source.AssemblyText.read roles text _ _ _ _ = parts
        rcases parts with ⟨stop,body⟩
        dsimp only
        cases Vive.Source.Bodies.instructionSelector? r <;>
          simp only [reduceCtorEq,Vive.Surface.failAt,bind,Except.bind,true_and,false_and]
        by_cases eq : body.size = (roles.start ctx.file r.number d.body).size <;> simp [eq,Vive.Surface.failAt,bind,Except.bind,pure,Except.pure]
        exact and_congr eq_comm eq_comm
    | logical head =>
      rw [← Logical.header_selected route]
      exact logical_eq auth ctx
    | moduleHeader =>
      simp only [FileImport.moduleRow,←Import.read_iff auth]
      rcases FileImport.parseRow FileImport.moduleDeclaration ctx.path r with _ | ⟨_,_⟩ <;>
        simp [bind,Except.bind,pure,Except.pure,eq_comm,and_comm]
    | fileGroup =>
      by_cases generated : ctx.sites[r.number-1]?.any (fun site => !site.changes.isEmpty)
      · simp [generated,Vive.Surface.failAt,bind,Except.bind]
      simp only [generated,if_false,not_false_eq_true,true_and,pure_bind,FileImport.readRow,←Import.read_iff auth]
      rcases FileImport.parseRow FileImport.declaration ctx.path r with _ | ⟨_,_⟩ <;>
        simp [bind,Except.bind,pure,Except.pure,eq_comm,and_comm]
      simp [and_assoc,exists_and_left]
    | metadata => simp [pure,Except.pure,eq_comm]
    | interface =>
      simp [bind_iff,pure,Except.pure,←and_assoc,exists_and_right]
      simp [eq_comm]

end ViveProofs.CoreSyntax.File
