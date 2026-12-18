-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Collection.Entry

/-! The production collector publishes precisely a well-formed fresh
    definition, in the arithmetic state and template context of the
    current declaration. -/
namespace ViveProofs.Parser.Family
open Vive.Surface (Site failAt)
open Vive.Surface.Frame (FamilyBody DeclarationFamilies TemplateSource DeclarationFamily TemplateFormal operandRoles)
open Vive.Surface.Frame.Collection (State publish prepare bodyMarker validate)
open Vive.Surface.Frame.DeclarationFamily (readLine header)
open Total (Result)

namespace Collection

private theorem fresh_iff {fs : DeclarationFamilies} : ¬fs.contains n ↔ fs[n]? = none := by
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  cases fs[n]? <;> simp

open Vive.Surface.Frame.FragmentLocals (logicalRows invalidHead? resolve)

private def part (f : TemplateSource) :=
  FamilyBody.make (f.firstLine-1) (f.firstLine-1+f.body.size) f.indent f.body

private def compiled (f : TemplateSource) (args : Array TemplateFormal) (written : Option (Array String)) : DeclarationFamily :=
  { toTemplateSource := f, parameters := args, locals := resolve f.statements f.assembly args f.body written,
    operandData := ⟨.pure (operandRoles args (logicalRows f.body)),rfl⟩ }

private def lexical (f : TemplateSource) (args : Array TemplateFormal) :=
  (Vive.Surface.Frame.directiveRows (logicalRows f.body)).findSome? (invalidHead? (args.map (Vive.Surface.Frame.Family.roleKey ·.key)))

private def targets (f : TemplateSource) (args : Array TemplateFormal) :=
  (operandRoles args (logicalRows f.body)).error?

private def multiple (f : TemplateSource) := f.statements && (f.body.filter bodyMarker).size > 1

open Vive.Surface.Frame.Collection (inputNames publicInputIssue?)

private theorem names_iff (f : TemplateSource) (line) :
    inputNames f line = .ok () ↔ DirectNames f line := by
  unfold inputNames DirectNames
  by_cases read : (f.exported && (f.headerText.contains '{' || f.headerText.contains '`')) = true
  · simp only [read,true_implies,←pasted.eq_def]
    cases Vive.Surface.lex f.file f.headerText line with
    | error e => simp [pure,Except.pure,bind,Except.bind]
    | ok ts =>
      simp only [Except.ok.injEq,exists_eq_left',← Array.find?_eq_none]
      cases h : (headerParts ts).find? pasted <;>
        simp only [bind,Except.bind,←headerParts.eq_def,h] <;> simp [pure,Except.pure,failAt]
  · simp [read,pure,Except.pure]

private theorem names_checked (f : TemplateSource) (line) : Result f.file (inputNames f line) := by
  unfold inputNames
  split
  · refine (Result.lex ..).bind fun ts _ => ?_
    dsimp only
    split
    · exact Result.syntaxError _ _
    · trivial
  · trivial

private theorem prepare_iff (f : TemplateSource) (args written) : prepare f args written site = .ok result ↔
    DirectNames f site.line ∧ publicInputIssue? f.exported args = none ∧
    validate f.file (part f) f.assembly = .ok () ∧ ¬multiple f ∧ lexical f args = none ∧
    targets f args = none ∧ compiled f args written = result := by
  simp only [prepare,←part.eq_def,←compiled.eq_def,←lexical.eq_def,←targets.eq_def,←multiple.eq_def]
  rw [←names_iff]
  cases inputNames f site.line <;> simp only [bind,Except.bind,reduceCtorEq,false_and,true_and]
  cases publicInputIssue? f.exported args <;>
    simp only [failAt,pure,Except.pure,reduceCtorEq,false_and,true_and]
  cases validate f.file (part f) f.assembly <;> cases multiple f <;>
    cases h : lexical f args <;> cases t : targets f args <;>
    simp [h,t,bind,Except.bind,pure,Except.pure,failAt]

private theorem prepare_checked (f : TemplateSource) (args written) : Result f.file (prepare f args written site) := by
  simp only [prepare,←part.eq_def,←compiled.eq_def,←lexical.eq_def,←targets.eq_def,←multiple.eq_def]
  refine (names_checked ..).bind fun _ _ => ?_
  split
  · exact Result.syntaxError _ _
  simp only [pure_bind]
  have ok : Result f.file (validate f.file (part f) f.assembly) := by
    unfold validate
    split
    · exact Result.syntaxError _ _
    · trivial
  apply ok.bind
  intro _ _
  by_cases many : multiple f = true
  · simp only [if_pos many]
    exact Result.syntaxError _ _
  simp only [if_neg many,pure_bind]
  split
  · exact Result.syntaxError _ _
  · trivial

attribute [local irreducible] prepare Vive.Source.RowHead.after? operandRoles

private theorem Publishes.ready (h : Publishes path lines statements s e) :
    prepare (e.family path).toTemplateSource e.params e.locals? e.name.toSite = .ok (e.family path) := by
  apply (prepare_iff ..).mpr
  have once : ¬(e.statements && (e.body.rows.filter bodyMarker).size > 1) := h.context ▸ h.once
  exact ⟨h.direct,h.defaults,(validate_iff (path:=path)).mpr h.allowed,once,h.lexical,h.targets,rfl⟩

/-- Reconstructing a publication from its header, rows and scope preserves every derived field. -/
theorem Publishes.restore (h : Publishes path lines statements s e) :
    Vive.Surface.Frame.Collection.restore (e.family path).toTemplateSource = .ok (e.family path) := by
  have source := Declared.definition_read.mpr h.header
  rw [←h.text] at source
  have line : (e.family path).sourceSite?.elim ((e.family path).firstLine-1) (·.2.1) = e.index+1 := by
    by_cases eq : e.body.first = e.index+1 <;> simp [Entry.family,eq]
  simp only [Vive.Surface.Frame.Collection.restore,line]
  simp only [Entry.family,Option.isSome_none,Bool.false_eq_true,↓reduceIte,source,bind,Except.bind,pure,Except.pure]
  exact h.ready

theorem Publishes.run (h : Publishes path lines statements s e) :
    publish path lines statements s = .ok (e.insert path s) := by
  have source := Declared.definition_read.mpr h.header
  rw [h.context,h.toDefinition.marker,h.toDefinition.visibility,h.index] at source
  have region := (Body.read_iff (path:=path)).mpr h.body
  rw [h.index] at region
  have unique := fresh_iff.mpr h.fresh
  have ready := h.ready
  conv at ready =>
    lhs
    arg 1
    dsimp only [Entry.family]
    rw [h.context,h.toDefinition.marker,h.toDefinition.visibility,h.mode,h.roles,h.text,h.index]
  simp only [publish,source,if_neg unique,region,ready,bind,Except.bind,pure,Except.pure]
  rfl

theorem publish_iff (live : s.pos < lines.size) : publish path lines stmt s = .ok next_ ↔
    ∃ e, Publishes path lines stmt s e ∧ e.insert path s = next_ := by
  constructor
  · intro run
    unfold publish at run
    obtain ⟨⟨name,params,keys⟩,head,read⟩ := Vive.Core.Result.bind_ok run
    dsimp only at read
    by_cases seen : s.families.contains name.text
    · simp [seen,failAt,bind,Except.bind] at read
    simp only [if_neg seen,pure_bind] at read
    obtain ⟨part,parsed,done⟩ := Vive.Core.Result.bind_ok read
    obtain ⟨family,prepared,inserted⟩ := Vive.Core.Result.bind_ok done
    obtain ⟨direct_,defaults_,nested,once,lexical_,targets_,equal⟩ := (prepare_iff ..).mp prepared
    let entry : Entry := ⟨s.pos,name,params,part,stmt,s.arithmetic,keys,
      Vive.Surface.Frame.FamilyDirective.assembly lines[s.pos]!.toSubstring,
      Vive.Surface.Frame.FamilyDirective.starts lines[s.pos]!.toSubstring "pub",s.roles,(FamilyBody.group lines s.pos).2⟩
    have ok : Definition path lines entry :=
      ⟨live,Directive.assembly_row _,Directive.starts_row _,Declared.definition_read.mp head,Body.read_iff.mp parsed,direct_,defaults_,validate_iff.mp nested,lexical_,targets_,rfl⟩
    refine ⟨entry,⟨ok,rfl,rfl,rfl,rfl,fresh_iff.mp seen,once⟩,?_⟩
    rw [←equal] at inserted
    exact Except.ok.inj inserted
  · rintro ⟨e,ok,rfl⟩; exact ok.run

theorem publish_checked (path lines stmt s) : Result path (publish path lines stmt s) := by
  unfold publish
  refine (Declared.definition_checked ..).bind ?_
  rintro ⟨n,args,keys⟩ _
  dsimp only
  by_cases dup : s.families.contains n.text
  · rw [if_pos dup]
    exact Result.syntaxError n.toSite s!"duplicate family '{n.text}'"
  simp only [if_neg dup,pure_bind]
  refine (Body.checked path lines _ (Vive.Surface.Frame.FamilyDirective.assembly lines[s.pos]!.toSubstring)).bind ?_
  intro b _
  exact (prepare_checked ..).bind fun _ _ => by trivial

end Collection

end ViveProofs.Parser.Family
