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
  | iteration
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

def Iteration (codes : Vive.Surface.Frame.Codes) (path : String) (row : ExpandedRow) (f : Vive.Surface.Frame.Family) :=
  if Vive.Source.Bodies.isNamespace row.text.toSubstring then f = once
  else Projection.Selected codes path row {} f

theorem iteration_iff : Vive.Surface.Frame.FamilyPass.iteration codes path row = .ok f ↔ Iteration codes path row f := by
  unfold Vive.Surface.Frame.FamilyPass.iteration Iteration
  split
  · simp [eq_comm]
  · exact Projection.selected_iff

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
      (made : Vive.Surface.Frame.CodeProjection.expand path lines s.pos s.output s.books fs = .ok group) :
      Step path lines mask fs s ⟨s.pos,group.next,.project,group.rows.toList⟩
        ⟨group.next,s.output ++ group.rows,true,group.books⟩
  | definition (at_ : route mask lines s.pos = .definition)
      (extent : Body.Extent lines (FamilyBody.groupEnd lines s.pos) stop (Vive.Surface.Frame.FamilyDirective.assembly lines[s.pos]!.toSubstring)) :
      Step path lines mask fs s ⟨s.pos,stop,.definition,[]⟩ ⟨stop,s.output,true,s.books⟩
  | instance_ (at_ : route mask lines s.pos = .instance_)
      (call : Declared.Document (Declared.UseSpec fs false) path (FamilyBody.group lines s.pos).2 (s.pos+1) u)
      (flat : ¬ Composed.Loops u)
      (emit : Output.Named u {line := s.pos+1} rows) (state : Output.Flow s.output rows b) :
      Step path lines mask fs s ⟨s.pos,(FamilyBody.group lines s.pos).1,.instance_ u,rows⟩ ⟨(FamilyBody.group lines s.pos).1,b,true,s.books⟩
  | repeated (at_ : route mask lines s.pos = .instance_)
      (call : Declared.Document (Declared.UseSpec fs false) path (FamilyBody.group lines s.pos).2 (s.pos+1) u)
      (loops : Composed.Loops u) (indexed : s.books.advance path s.output = .ok books)
      (emit : Composed.Expanded books.codes path fs u {line := s.pos+1} rows) (state : Output.Flow s.output rows b) :
      Step path lines mask fs s ⟨s.pos,(FamilyBody.group lines s.pos).1,.repeated u,rows⟩ ⟨(FamilyBody.group lines s.pos).1,b,true,books⟩
  | iteration (at_ : route mask lines s.pos = .iteration)
      (indexed : s.books.advance path s.output = .ok books)
      (family : Iteration books.codes path (original (s.pos+1) (FamilyBody.group lines s.pos).2) f)
      (body : Body lines (FamilyBody.group lines s.pos).1 part)
      (made : Composed.Plan books.codes path fs (masked mask) ⟨f,part⟩ buf.toList) :
      Step path lines mask fs s ⟨s.pos,part.stop,.iteration,(enclose (copy lines s.pos) buf).toList⟩
        ⟨part.stop,s.output ++ enclose (copy lines s.pos) buf,true,books⟩
  | selection (at_ : route mask lines s.pos = .selection)
      (block : Block path lines s.pos b) (plain : ¬ Composed.Needed (masked mask) b)
      (emit : Output.Selection path b rows) (state : Output.Flow s.output rows buf) :
      Step path lines mask fs s ⟨s.pos,b.body.stop,.selection b,rows⟩
        ⟨b.body.stop,buf,true,s.books⟩
  | instances (at_ : route mask lines s.pos = .selection)
      (block : Block path lines s.pos b) (nested : Composed.Needed (masked mask) b)
      (indexed : s.books.advance path s.output = .ok books)
      (made : Composed.Plan books.codes path fs (masked mask) b buf.toList) :
      Step path lines mask fs s ⟨s.pos,b.body.stop,.instances b,buf.toList⟩
        ⟨b.body.stop,s.output ++ buf,true,books⟩
  | assembly (at_ : route mask lines s.pos = .literal) (picked : leafEnd? lines s.pos = some stop)
      (indexed : s.books.advance path s.output = .ok books)
      (emits : Staged.Output (leafUse path lines s.pos stop books.codes) "" rows) :
      Step path lines mask fs s ⟨s.pos,stop,.assembly,rows⟩ ⟨stop,append s.output rows,true,books⟩
  | literal (at_ : route mask lines s.pos = .literal) (plain : leafEnd? lines s.pos = none) (state : Output.Flow s.output [copy lines s.pos] b) :
      Step path lines mask fs s ⟨s.pos,s.pos+1,.literal,[copy lines s.pos]⟩ ⟨s.pos+1,b,s.expanded,s.books⟩

/-- A projection event carries a derivation of its rows and any requested lookup. -/
theorem Step.projected (step : Step path lines mask fs s e t) (cause : e.cause = .project) :
    Projection.Expansion path lines s.pos s.output fs s.books t.books e.stop e.rows := by
  cases step <;> try contradiction
  exact Projection.expanded (by assumption)

theorem Step.span (h : Step path lines mask fs s e t) : e.first = s.pos ∧ e.stop = t.pos := by
  cases h <;> exact ⟨rfl,rfl⟩

theorem Step.written (h : Step path lines mask fs s e t) :
    t.output.toList = s.output.toList ++ e.rows := by
  cases h with
  | hidden | lookup | project | iteration | definition | instances | assembly => simp [append]
  | instance_ _ _ _ _ flow | repeated _ _ _ _ _ flow | literal _ _ flow | selection _ _ _ _ flow => exact flow

theorem Step.expanded (h : Step path lines mask fs s e t) : t.expanded = (s.expanded || e.cause.changed) := by
  cases h <;> simp [Cause.changed]

theorem Step.forward (h : Step path lines mask fs s e t) (live : s.pos < lines.size) :
    s.pos < t.pos ∧ t.pos ≤ lines.size := by
  cases h with
  | selection _ block | instances _ block => obtain ⟨_,_,_⟩ := block.bounds live; dsimp only; omega
  | iteration _ _ _ body _ =>
    have := FamilyBody.group_bounds live
    obtain ⟨_,_,_⟩ := body.bounds
    dsimp only; omega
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
