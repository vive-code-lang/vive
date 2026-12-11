-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Note
import ViveProofs.CoreSyntax.Import.Group
import ViveProofs.CoreSyntax.File.Group
import ViveProofs.CoreSyntax.File.Resume

/-! The transition for each declaration route in a mixed file.
    Braced and logical bodies have their source grammars; the other
    directives update the indicated module context. The raw words
    of a physical instruction derive from the Core token grammar. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source (Declaration)
open Vive.Source.Bodies (Context State directive namespacePrefix)
open Vive.Source.Rows (Row Cursor Extent)
open Header (bind_iff)

def PhysicalStep (ctx : Context) (r : Row) (s t : State) :=
  ∃ ws blocks, Words s.blocks.current r ws ∧
    s.blocks.add ctx.calls.nominals (located ctx.file r ws) = .ok blocks ∧ {s with blocks} = t

def LogicalStep (text : String) (ctx : Context) (r : Row) (s t : State) (skip : Extent) : Prop :=
  let h := Logical.headerAt ctx r
  if h.declaration.isTypedAssembly then
    ctx.requirePlain r.number r.number = .ok () ∧ {s with blocks.current := some h.declaration} = t ∧ skip = {}
  else if h.declaration.words.head? = some "foreign" then
    ∃ ds, Vive.Surface.Frame.Interface.elaborate ctx.calls h.declaration = .ok ds ∧ s.append ds = t ∧ skip = {}
  else Logical.Lowered ctx s text r t skip

def Event (text : String) (ctx : Context) (r : Row) (s t : State) (skip : Extent) : Prop :=
  match directive ctx.headers ctx.interfaces r s.blocks.current ctx.surfaceNotes with
  | none => PhysicalStep ctx r s t ∧ skip = {} ∧ ctx.requirePlain r.number r.number = .ok ()
  | some (.surface d) => ∃ src, Text.Suffix text r.after.byte src ∧ Embedded.EmbeddedStep ctx r src s d t skip
  | some (.instructions d) =>
    match Vive.Source.AssemblyText.prepare r.slice with
    | .error _ => False
    | .ok roles =>
      let start := roles.start ctx.file r.number d.body
      let (stop,body) := Vive.Source.AssemblyText.read roles text (Vive.Source.AssemblyText.width r.slice) ctx.file r.after start
      Vive.Source.Bodies.instructionSelector? r = none ∧ body.size ≠ start.size ∧
        t = {s with blocks.current := some {d with body}} ∧ skip = r.after.extent stop
  | some (.logical _) => LogicalStep text ctx r s t skip
  | some (.interface stop ds) => ds.foldlM (ctx.elaborate r) s = .ok t ∧ skip = r.after.extent stop
  | some (.note n) => t = s ∧ skip = r.after.extent (Vive.Source.Bodies.afterNote r n)
  | some .fileGroup =>
    ∃ deps, (¬ctx.sites[r.number-1]?.any (fun site => !site.changes.isEmpty) ∧
      Import.WrittenGroup r.number (Vive.Source.lineTokens r.slice) deps) ∧
      s.append (deps.toArray.map fun d => {header := ⟨d.line,["import",d.name],ctx.file,1⟩}) = t ∧ skip = {}
  | some .quotedImport =>
    ∃ ws, (ctx.requirePlain r.number r.number = .ok () ∧
      Vive.Source.PathLiteral.read (Vive.Source.lineTokens r.slice) = .ok ws) ∧
      s.append #[{header := ⟨r.number,ws,ctx.file,1⟩}] = t ∧ skip = {}
  | some .metadata => t = s ∧ skip = {}
  | some .arithmetic =>
    ∃ mode, Vive.Surface.Frame.arithmeticMode? r.slice = some mode ∧ {s with arithmetic := mode} = t ∧ skip = {}
  | some .namespace_ =>
    ∃ qualifier, namespacePrefix ctx.path r.number r.slice = .ok qualifier ∧ {s with qualifier} = t ∧ skip = {}
  | some .places =>
    ∃ policy, Vive.Surface.Frame.Logical.readPlaceSettings ctx.path r.number r.slice.toString s.defaults = .ok policy ∧
      {s with defaults := policy.1, arithmetic := policy.2.getD s.arithmetic} = t ∧ skip = {}

private theorem physical_eq (at_ : Authored text r) (ctx : Context) (s t : State) :
    PhysicalStep ctx r s t ↔ ∃ b, s.blocks.read ctx.calls.nominals ctx.file r = .ok b ∧ {s with blocks := b} = t := by
  constructor
  · rintro ⟨ws,b,lex,run,eq⟩
    have loc := (line_iff (current := s.blocks.current) (file := ctx.file) at_).mpr ⟨_,lex,rfl⟩
    rw [←loc] at run
    exact ⟨b,run,eq⟩
  · rintro ⟨b,run,eq⟩
    obtain ⟨ws,lex,loc⟩ := (line_iff (current := s.blocks.current) (file := ctx.file) at_).mp rfl
    simp only [Vive.Source.Blocks.State.read,loc] at run
    exact ⟨ws,b,lex,run,eq⟩

private theorem logical_eq (auth : Authored text r) (ctx : Context) :
    ctx.logical r s (Logical.headerAt ctx r) = .ok (t,skip) ↔ LogicalStep text ctx r s t skip := by
  unfold LogicalStep
  dsimp only
  split
  · rename_i assembly
    unfold Logical.headerAt at assembly ⊢
    cases checked : ctx.requirePlain r.number r.number with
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
  simp only [Context.step,Event]
  cases route : directive ctx.headers ctx.interfaces r s.blocks.current ctx.surfaceNotes with
  | none =>
    cases raw : ctx.requirePlain r.number r.number with
    | error _ => simp [raw,bind,Except.bind]
    | ok _ =>
      simp [raw,physical_eq auth,bind_iff,pure,Except.pure,←and_assoc,exists_and_right]
      simp [eq_comm]
  | some k =>
    cases k with
    | surface d => exact Embedded.surface_at_iff auth ctx
    | instructions d =>
      simp only [Context.instructions,auth.source]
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
    | arithmetic =>
      cases Vive.Surface.Frame.arithmeticMode? r.slice <;> simp [Vive.Surface.failAt,pure,Except.pure,eq_comm]
    | quotedImport =>
      cases ctx.requirePlain r.number r.number <;>
        cases Vive.Source.PathLiteral.read (Vive.Source.lineTokens r.slice) <;>
        simp [Vive.Surface.failAt,bind,Except.bind,pure,Except.pure,eq_comm]
    | fileGroup =>
      by_cases generated : ctx.sites[r.number-1]?.any (fun site => !site.changes.isEmpty)
      · simp [generated,Vive.Surface.failAt,bind,Except.bind]
      simp only [generated,if_false,not_false_eq_true,true_and,pure_bind,←Import.group_iff]
      cases Vive.Source.fileGroup? r <;> simp [Vive.Surface.failAt,pure,Except.pure]
      rw [←Array.toList_map,Array.toArray_toList]
      exact and_congr_right (fun _ => eq_comm)
    | note | metadata => simp [pure,Except.pure,eq_comm]
    | namespace_ | places | interface =>
      simp [bind_iff,pure,Except.pure,←and_assoc,exists_and_right]
      simp [eq_comm]

end ViveProofs.CoreSyntax.File
