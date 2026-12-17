-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Plan
import ViveProofs.Parser.Family.Collection.Document
import ViveProofs.Parser.Family.Grammar.Declared

/-! Look through a collected environment to its actual defining
    header, lexical mode and body. Each stored body row corresponds
    to the same ordinal and width in the original source file. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (DeclarationFamily RowOrigin)
open CoreSyntax.Comments (Input Protected)
open Grammar (Derives)
open Grammar.Lexical (vocabulary)

namespace Collection

theorem Origin.publication (h : Origin path source key d) :
    ∃ lines e earlier s, Input source lines ∧ Walk path lines (Protected source) {} earlier s ∧
      Visible path lines (Protected source) e ∧ Publishes path lines e.statements s e ∧ e.name.text = key ∧ e.family path = d := by
  obtain ⟨lines,_,_,doc,e,mem,word,eq⟩ := h
  obtain ⟨earlier,_,s,_,_,prior,hit,_⟩ := doc.walk.cut mem
  exact ⟨lines,e,earlier,s,doc.input,prior,doc.walk.visible mem,hit.published.2.2.2.1,word,eq⟩

theorem Origin.parameters (h : Origin path source key d) :
    d.file = path ∧ 2 ≤ d.firstLine ∧ d.names.toList.Nodup ∧ 0 < d.indent := by
  obtain ⟨_,e,_,_,_,_,_,pub,_,rfl⟩ := h.publication
  have := (Vive.Surface.Frame.FamilyBody.group_bounds pub.live).1
  have := pub.body.bounds.1
  exact ⟨rfl,by dsimp [Entry.family]; omega,pub.toDefinition.distinct,pub.body.positive⟩

theorem Origin.assembly (h : Origin path source key d) (staged : d.assembly) : d.statements := by
  obtain ⟨_,e,_,_,_,_,see,pub,_,rfl⟩ := h.publication
  exact see.2.2.1.mpr (.inr (pub.staged.mp staged))

/-- All authored header rows, ending just before the template body. -/
def declarationText (lines : Array String) (d : DeclarationFamily) :=
  String.intercalate "\n" (lines.extract (d.declarationSite.2.1-1) (d.firstLine-1)).toList

theorem Origin.header (h : Origin path source key d) (schema : Form.Schema g) :
    ∃ lines ts name written, Input source lines ∧ ¬Protected source d.declarationSite.2.1 ∧ name.text = key ∧
      Scanned path (declarationText lines d) d.declarationSite.2.1 ts ∧ Whole (Declared.Definition d.statements d.assembly d.exported) path ts (name,d.parameters,written) ∧
      d.locals = Vive.Surface.Frame.FragmentLocals.resolve d.statements d.assembly d.parameters d.body written ∧
      Derives g vocabulary (.ref (Form.definitionName d.statements)) ts.toList.dropLast := by
  have marker := h.assembly
  obtain ⟨lines,e,_,_,input,_,see,pub,word,rfl⟩ := h.publication
  obtain ⟨ts,scan,whole,grammar⟩ := Form.definition_syntax schema pub.header marker
  rw [Entry.site]
  refine ⟨lines,ts,e.name,e.locals?,input,see.1,word,?_,whole,rfl,grammar⟩
  rw [declarationText,Entry.site]
  change Scanned path (String.intercalate "\n" (lines.extract e.index e.body.first).toList) (e.index+1) ts
  have count : e.body.first = Vive.Surface.Frame.FamilyBody.groupEnd lines e.index := pub.body.bounds.1
  rw [count,←Body.group_text pub.live]
  exact scan

theorem Origin.body (h : Origin path source key d) :
    ∃ lines part, Input source lines ∧ Body lines (d.firstLine-1) part d.assembly ∧ part.rows = d.body ∧ part.indent = d.indent ∧
      Clean part d.assembly := by
  obtain ⟨lines,e,_,_,input,_,_,pub,_,rfl⟩ := h.publication
  refine ⟨lines,e.body,input,?_,rfl,rfl,pub.allowed⟩
  change Body lines e.body.first e.body e.assembly
  rw [pub.body.bounds.1,pub.toDefinition.marker]
  exact pub.body

theorem Origin.member (h : Origin path source key d) (live : j < d.body.size) :
    ∃ original, (source.splitOn "\n")[d.firstLine+j-1]? = some original ∧ d.body[j].length = original.length ∧
      ((Body.state d.body 0 d.assembly j).depth = 0 → ¬Forbidden (d.body[j].toList.drop d.indent)) := by
  obtain ⟨lines,part,input,region,body,depth,clean⟩ := h.body
  have at_ : j < part.rows.size := by rwa [body]
  obtain ⟨row,idx,eq⟩ := region.authored input at_
  have ok := clean j at_
  have positive := h.parameters.2.1
  rw [show d.firstLine+j-1 = d.firstLine-1+j by omega]
  simp only [body,depth] at eq ok
  exact ⟨row,idx,eq,ok⟩

def site (d : DeclarationFamily) (j : Nat) (keys : Vive.Surface.Frame.LocalKeys := {})
    (env? : Option Vive.Surface.Frame.Substitution.Bindings := none) : RowOrigin :=
  let workerInputs := env?.elim [] fun env => d.locals.workers.inputs j env
  let pending := env?.elim [] fun env => d.locals.workers.inputs j env true
  {number:=d.firstLine+j, file:=some d.file, statement?:=d.statement?, role:=Vive.Surface.Frame.templateRole d.literal j,
   fragment := if keys.isEmpty && workerInputs.isEmpty && pending.isEmpty && !d.body[j]!.contains '{' then none else
     some {source:=d.body[j]!,keys,workerInputs,pending}}

def callSite (d : DeclarationFamily) (j : Nat) (keys : Vive.Surface.Frame.LocalKeys)
    (env : Vive.Surface.Frame.Substitution.Bindings) (privateRoots : Vive.Surface.Frame.PrivateRoots := .pure {}) (instance? : Option Vive.Surface.Frame.FamilyInstance := none) :=
  {site d j keys (some env) with caller := env, privateRoots,instance?}

section
open Vive.Surface.Frame Vive.Surface.Frame.Substitution

/-- A role is lexical exactly when its header is active and no
    active inner header classifies the occurrence as a type. -/
def WorkerRole (sites : WorkerSites) (j distance : Nat) (env : Vive.Surface.Frame.Substitution.Bindings) (pending := false) :=
  ∃ site ∈ sites[j]?.getD [], site.distance = distance ∧
    (if pending then site.pending env else site.inherited?.isNone) = true ∧
    (∀ c ∈ site.conditions, (bindName env c.key == c.token) = c.present) ∧
    ∀ cs ∈ site.annotations, ¬∀ c ∈ cs, (bindName env c.key == c.token) = c.present

theorem worker_role_iff (sites : WorkerSites) :
    distance ∈ sites.inputs j env pending ↔ WorkerRole sites j distance env pending := by
  simp [WorkerSites.inputs,WorkerRole,List.mem_filterMap,List.all_eq_true,List.any_eq_false,and_comm,and_assoc,and_left_comm]

theorem declared_worker_unbound (d : DeclarationFamily) (q : Qualifier) (active : WorkerRole d.locals.workers j distance env) :
    q.binding? values name label (callSite d j keys env frames which).fragment distance rowText = none := by
  have marked := (worker_role_iff _).mpr active
  have nonempty := List.ne_nil_of_mem marked
  simp only [callSite,site,Option.elim,List.isEmpty_eq_false_iff.mpr nonempty,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  exact Diagnostics.Substitution.worker_input _ _ marked

theorem selected_worker_unbound (body : Body lines first b asm) (q : Qualifier)
    (active : WorkerRole (WorkerSites.declarations b.rows) j distance env) :
    q.binding? values name label (b.slot j env).fragment distance rowText = none := by
  have marked := (worker_role_iff _).mpr active
  have nonempty := List.ne_nil_of_mem marked
  have cached : b.workers.get = WorkerSites.declarations b.rows := by rw [body.2.2.2.2.2]; rfl
  simp only [FamilyBody.slot,Vive.Surface.Frame.LocalRow.authored?,cached,List.isEmpty_eq_false_iff.mpr nonempty,
    Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  exact Diagnostics.Substitution.worker_input _ _ marked

end

theorem Origin.render_iff (h : Origin path source key d) (live : j < d.body.size) :
    d.expandRow j env pad keys frames which = .ok out ↔ Assembly.Issued (fun _ => Vive.Surface.Frame.workerBody d.body j env) path (callSite d j keys env frames which) d.body[j] d.indent (Vive.Surface.Frame.Assembly.bindings d.literal d.indent j env) pad (.ok out) := by
  have file := h.parameters.1
  unfold DeclarationFamily.expandRow
  rw [getElem!_pos d.body j live,←file]
  exact Assembly.issued_iff

end Collection

end ViveProofs.Parser.Family
