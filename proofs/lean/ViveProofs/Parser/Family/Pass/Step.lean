-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Pass.Trigger
import ViveProofs.Parser.Family.Assembly.Stage
import ViveProofs.Parser.Family.Projection.Expansion
import ViveProofs.Parser.Family.Composed.Emission

/-! A declaration pass step records the consumed physical interval
    and the exact rows it emits. The cause retains the selected
    definition or static block, including its parameters. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow TemplateScope StaticBlock FamilyBody)
open Vive.Surface.Frame.FamilyPass
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Core.Result (bind_ok)

namespace Pass
open Vive.Surface.Frame.FamilyOutput (Buffer once dedent)

inductive Cause where
  | hidden
  | lookup (generated : List String)
  | project
  | definition
  | instance_ (use : Use)
  | repeated (use : Use)
  | selection (block : StaticBlock)
  | instances (block : StaticBlock)
  | assembly
  | literal

def Cause.changed : Cause → Bool
  | .hidden | .literal => false
  | _ => true

structure Event where
  first : Nat
  stop : Nat
  cause : Cause
  rows : List ExpandedRow

def copy (lines : Array String) (i : Nat) := original (i+1) lines[i]!

section
open Vive.Surface

/-- Only the selector after the complete binder can request a catalog. -/
def Scoped (ts : Array Token) (c : Cursor) :=
  Frame.Family.namedSource c.tokenAt.text || Frame.Family.Range.computed ts c.pos || ts.any (·.text == "::") c.pos

def Direct (codes : Frame.Codes) (fields : Frame.Family.Binders) (c : Cursor) (f : Frame.Family) :=
  let scope := some (Frame.Family.Scope.inRows codes {})
  ∃ t, (∃ rows, HeaderRows scope fields.tuple fields.fields.size c rows t ∧ Delivered scope fields c t rows f) ∧
    (token t).text = "<eof>"

def Iteration (path : String) (lines : Array String) (mask : Nat → Bool) (s : State)
    (b : StaticBlock) (p : Option Frame.CodeProjection.Prefix) :=
  if Vive.Source.Bodies.isNamespace lines[s.pos]!.toSubstring then
    ∃ books, s.books.advance path s.output = .ok books ∧ ∃ body,
      Body lines (FamilyBody.groupEnd lines s.pos) body ∧ (⟨once,body⟩,some books) = (b,p)
  else ∃ ts first, Block.Capture path lines s.pos ts first ∧
    ∃ fields c, LoopHead false false {path,tokens:=ts} fields c ∧
    if Scoped ts c then
      ∃ books, s.books.advance path s.output = .ok books ∧ ∃ f, Direct books.codes fields c f ∧
        ∃ body, Body lines first body ∧ (⟨f,body⟩,some books) = (b,p)
    else Block path lines s.pos b ∧ match p with
      | none => ¬ Composed.Needed mask b
      | some books => Composed.Needed mask b ∧ s.books.advance path s.output = .ok books

private theorem remaining (h : LoopHead false false {path,tokens:=ts} fields c) :
    Vive.Surface.Pass.finish (Frame.familyHeader none <* expect "<eof>") {path,tokens:=ts} =
    Vive.Surface.Pass.finish (fields.select none <* expect "<eof>") c := by
  have got := loopHead_iff.mpr h
  unfold Reads at got
  simp only [Frame.familyHeader,Option.isSome_none,seqLeft_eq_bind,bind_assoc,Vive.Surface.Pass.finish,bind,EStateM.bind,got]

theorem iteration_iff (live : s.pos < lines.size) :
    Frame.FamilyPass.iteration path lines mask s = .ok (b,p) ↔ Iteration path lines mask s b p := by
  unfold Frame.FamilyPass.iteration Frame.FamilyPass.selection Iteration
  split <;> simp only [bind_assoc,pure_bind]
  · simp only [Layout.bind_result,Body.read_iff,pure,Except.pure,Except.ok.injEq]
  simp only [Layout.bind_result,Prod.exists,Block.capture_iff live,finish_iff,loopHead_iff]
  refine exists_congr fun ts => exists_congr fun first => and_congr_right fun cap => ?_
  refine exists_congr fun fields => exists_congr fun c => and_congr_right fun head => ?_
  by_cases wants : Scoped ts c <;> unfold Scoped at wants ⊢ <;>
    simp only [wants,↓reduceIte,bind_assoc,pure_bind]
  · simp only [Layout.bind_result,Body.read_iff,Prod.exists,Direct,end_check,delivered_iff,pure,Except.pure,Except.ok.injEq,
      exists_eq_left',exists_and_left,bind_assoc]
    constructor
    · rintro ⟨books,ok,f,_,⟨t,rows,eof,_⟩,body⟩
      exact ⟨books,ok,f,⟨t,rows,eof⟩,body⟩
    · rintro ⟨books,ok,f,⟨t,rows,eof⟩,body⟩
      exact ⟨books,ok,f,_,⟨t,rows,eof,rfl⟩,body⟩
  simp only [← Block.read_iff live,StaticBlock.read,(Block.capture_iff live).mpr cap,bind,Except.bind,remaining head]
  cases picked : Vive.Surface.Pass.finish (fields.select none <* expect "<eof>") c <;>
    cases body : Frame.FamilyBody.read path lines first <;> simp [picked,body,pure,Except.pure]
  rename_i pickedFamily part
  by_cases same : (⟨pickedFamily.1,part⟩ : StaticBlock) = b <;>
    by_cases needs : Frame.FamilyOutput.composed mask ⟨pickedFamily.1,part⟩ <;>
    cases p <;> cases index : s.books.advance path s.output <;> simp_all [←Composed.needed_iff]

/-- Import ordering can recognize a flat copy before preceding catalogs are available. -/
theorem unscoped_iff (live : s.pos < lines.size) :
    Frame.FamilyPass.selection path lines mask s.pos = .ok (.literal b) ↔ Iteration path lines mask s b none := by
  rw [← iteration_iff live]
  unfold Frame.FamilyPass.iteration
  cases Frame.FamilyPass.selection path lines mask s.pos with
  | error => simp [bind,Except.bind]
  | ok pick => cases pick <;> simp [Layout.bind_result,pure,Except.pure]

theorem Iteration.bounds (h : Iteration path lines mask s b p) (live : s.pos < lines.size) :
    s.pos < b.body.stop ∧ b.body.stop ≤ lines.size := by
  unfold Iteration at h
  split at h
  · obtain ⟨_,_,_,body,eq⟩ := h; cases eq
    have : s.pos < FamilyBody.groupEnd lines s.pos := (FamilyBody.group_bounds live).1
    obtain ⟨_,_,_⟩ := body.bounds
    dsimp only; omega
  obtain ⟨_,_,cap,_,_,_,h⟩ := h
  split at h
  · obtain ⟨_,_,_,_,_,body,eq⟩ := h; cases eq
    have := cap.range live
    obtain ⟨_,_,_⟩ := body.bounds
    dsimp only; omega
  obtain ⟨_,_,_⟩ := h.1.bounds live
  omega

theorem Iteration.flat (h : Iteration path lines mask s b none) : Block path lines s.pos b := by
  unfold Iteration at h
  split at h
  · simp at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h
  · simp at h
  exact h.1

end

theorem enclose_rows (row : ExpandedRow) (b : Buffer) :
    (enclose row b).toList = if Vive.Source.Bodies.isNamespace row.text.toSubstring
      then ([row] ++ b.toList) ++ [dedent row.origin.number] else b.toList := by
  unfold enclose
  split <;> simp

def append (s : Buffer) (rows : List ExpandedRow) := s ++ rows.toArray

noncomputable def masked (mask : Nat → Prop) (i : Nat) := by
  classical
  exact decide (mask i)

theorem masked_eq (ok : Collection.Mask hidden mask) : hidden.contains = masked mask := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa [masked] using ok i

open Vive.Surface.Frame.FamilyAssembly (leafEnd? leafUse)

inductive Step (path : String) (lines : Array String) (mask : Nat → Prop) (fs : TemplateScope) (s : State) :
    Event → State → Prop where
  | hidden (at_ : route mask lines s.pos = .hidden) :
      Step path lines mask fs s ⟨s.pos,s.pos+1,.hidden,[copy lines s.pos]⟩
        ⟨s.pos+1,append s.output [copy lines s.pos],s.expanded,s.books⟩
  | lookup (at_ : route mask lines s.pos = .lookup) (out : Lookup.Expansion (Lookup.block path lines s.pos) rows) :
      Step path lines mask fs s ⟨s.pos,s.pos+1,.lookup rows,rows.map (original (s.pos+1))⟩
        ⟨s.pos+1,append s.output (rows.map (original (s.pos+1))),true,s.books⟩
  | project (at_ : route mask lines s.pos = .project)
      (made : Vive.Surface.Frame.CodeProjection.expand path lines s.pos s.output s.books = .ok group) :
      Step path lines mask fs s ⟨s.pos,group.next,.project,group.rows.toList⟩
        ⟨group.next,s.output ++ group.rows,true,group.books⟩
  | definition (at_ : route mask lines s.pos = .definition)
      (extent : Body.Extent lines (FamilyBody.groupEnd lines s.pos) stop (Vive.Surface.Frame.FamilyDirective.assembly lines[s.pos]!.toSubstring)) :
      Step path lines mask fs s ⟨s.pos,stop,.definition,[]⟩ ⟨stop,s.output,true,s.books⟩
  | instance_ (at_ : route mask lines s.pos = .instance_)
      (call : Declared.Document (Declared.UseSpec fs false) path (FamilyBody.group lines s.pos).2 (s.pos+1) u)
      (flat : ¬ Composed.Loops u)
      (emit : Output.Named u {line := s.pos+1} rows) (state : Output.Flow s.output rows b) :
      Step path lines mask fs s ⟨s.pos,(FamilyBody.group lines s.pos).1,.instance_ u,rows⟩
        ⟨(FamilyBody.group lines s.pos).1,b,true,s.books⟩
  | repeated (at_ : route mask lines s.pos = .instance_)
      (call : Declared.Document (Declared.UseSpec fs false) path (FamilyBody.group lines s.pos).2 (s.pos+1) u)
      (loops : Composed.Loops u) (indexed : s.books.advance path s.output = .ok books)
      (emit : Composed.Expanded books.codes path fs u {line := s.pos+1} rows) (state : Output.Flow s.output rows b) :
      Step path lines mask fs s ⟨s.pos,(FamilyBody.group lines s.pos).1,.repeated u,rows⟩ ⟨(FamilyBody.group lines s.pos).1,b,true,books⟩
  | selection (at_ : route mask lines s.pos = .selection)
      (block : Iteration path lines (masked mask) s b none)
      (emit : Output.Selection path b rows) (state : Output.Flow s.output rows buf) :
      Step path lines mask fs s ⟨s.pos,b.body.stop,.selection b,rows⟩
        ⟨b.body.stop,buf,true,s.books⟩
  | instances (at_ : route mask lines s.pos = .selection)
      (block : Iteration path lines (masked mask) s b (some books))
      (made : Composed.Plan books.codes path fs (masked mask) b buf.toList) :
      Step path lines mask fs s ⟨s.pos,b.body.stop,.instances b,(enclose (copy lines s.pos) buf).toList⟩
        ⟨b.body.stop,s.output ++ enclose (copy lines s.pos) buf,true,books⟩
  | assembly (at_ : route mask lines s.pos = .literal) (picked : leafEnd? lines s.pos = some stop)
      (indexed : s.books.advance path s.output = .ok books)
      (emits : Staged.Output (leafUse path lines s.pos stop books.codes) "" rows) :
      Step path lines mask fs s ⟨s.pos,stop,.assembly,rows⟩ ⟨stop,append s.output rows,true,books⟩
  | literal (at_ : route mask lines s.pos = .literal) (plain : leafEnd? lines s.pos = none) (state : Output.Flow s.output [copy lines s.pos] b) :
      Step path lines mask fs s ⟨s.pos,s.pos+1,.literal,[copy lines s.pos]⟩ ⟨s.pos+1,b,s.expanded,s.books⟩

/-- A projection event carries a derivation of its rows and any requested lookup. -/
theorem Step.projected (step : Step path lines mask fs s e t) (cause : e.cause = .project) :
    Projection.Expansion path lines s.pos s.output s.books t.books e.stop e.rows := by
  cases step <;> try contradiction
  exact Projection.expanded (by assumption)

theorem Step.span (h : Step path lines mask fs s e t) : e.first = s.pos ∧ e.stop = t.pos := by
  cases h <;> exact ⟨rfl,rfl⟩

theorem Step.written (h : Step path lines mask fs s e t) :
    t.output.toList = s.output.toList ++ e.rows := by
  cases h with
  | hidden | lookup | project | definition | instances | assembly => simp [append]
  | instance_ _ _ _ _ flow | repeated _ _ _ _ _ flow | literal _ _ flow | selection _ _ _ flow => exact flow

theorem Step.expanded (h : Step path lines mask fs s e t) : t.expanded = (s.expanded || e.cause.changed) := by
  cases h <;> simp [Cause.changed]

theorem Step.forward (h : Step path lines mask fs s e t) (live : s.pos < lines.size) :
    s.pos < t.pos ∧ t.pos ≤ lines.size := by
  cases h with
  | selection _ block | instances _ block => exact block.bounds live
  | @project group _ _ => exact group.progress
  | assembly _ picked => exact Staged.leaf_span live picked
  | instance_ | repeated => exact FamilyBody.group_bounds live
  | definition _ extent =>
    have first : s.pos < FamilyBody.groupEnd lines s.pos ∧ FamilyBody.groupEnd lines s.pos ≤ lines.size :=
      FamilyBody.group_bounds live
    have := extent.order
    have := extent.within first.2
    dsimp only; omega
  | _ => dsimp only; omega

end Pass

end ViveProofs.Parser.Family
