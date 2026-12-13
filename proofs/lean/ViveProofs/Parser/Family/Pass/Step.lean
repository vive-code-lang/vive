-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Pass.Trigger
import ViveProofs.Parser.Family.Assembly.Stage
import ViveProofs.Parser.Family.Projection.Expansion
import ViveProofs.Parser.Family.Composed.Emission

/-! A declaration pass step records the consumed physical interval
    and the exact rows it emits. The cause retains the selected
    definition or static block, including its parameters. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow TemplateScope StaticBlock)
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
    (enclose row b).rows.toList = if Vive.Source.Bodies.isNamespace row.text.toSubstring
      then ([row] ++ b.rows.toList) ++ [dedent row.origin.number] else b.rows.toList := by
  unfold enclose
  split <;> simp

private theorem noMode (ns : Vive.Source.Bodies.isNamespace row) :
    Vive.Surface.Frame.arithmeticMode? row = none := by
  have n : row.front = 'n' := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ns).1
  simp [Vive.Surface.Frame.arithmeticMode?,Vive.Surface.Frame.FamilyDirective.starts,
    Vive.Surface.Frame.FamilyDirective.after,Vive.Source.RowHead.dropPrefix?,n,show "arithmetic".isEmpty = false by decide,
    show "arithmetic".front = 'a' by decide]

private theorem enclose_flow (row : ExpandedRow) (b : Buffer)
    (body : Output.current prior b.rows.toList b.arithmetic) :
    Output.Flow {arithmetic:=prior} (enclose row b).rows.toList (enclose row b) := by
  rw [enclose_rows]
  unfold enclose
  split
  next ns =>
    let start : Buffer := {rows:=#[row],arithmetic:=prior}
    have head : Output.Flow {arithmetic:=prior} [row] start := by
      apply Output.flow_iff.mp
      simp [Buffer.add,start,noMode ns]
    let mid := {b with rows:=#[row] ++ b.rows}
    have inner : Output.Flow start b.rows.toList mid := ⟨by simp [start,mid],body⟩
    have end_ : Output.Flow mid [dedent row.origin.number] {mid with rows:=mid.rows.push (dedent row.origin.number)} :=
      Output.flow_iff.mp rfl
    exact (head.append inner).append end_
  next => exact ⟨rfl,body⟩

def append (s : Buffer) (rows : List ExpandedRow) := {s with rows:=s.rows ++ rows.toArray}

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
      (made : Vive.Surface.Frame.CodeProjection.expand path lines s.pos s.output.rows s.books fs = .ok group) :
      Step path lines mask fs s ⟨s.pos,group.next,.project,group.rows.toList⟩
        ⟨group.next,{s.output with rows := s.output.rows ++ group.rows},true,group.books⟩
  | definition (at_ : route mask lines s.pos = .definition) (extent : Body.Extent lines (s.pos+1) stop) :
      Step path lines mask fs s ⟨s.pos,stop,.definition,[]⟩ ⟨stop,s.output,true,s.books⟩
  | instance_ (at_ : route mask lines s.pos = .instance_)
      (call : Declared.Document (Declared.UseSpec fs false) path lines[s.pos]! (s.pos+1) u)
      (flat : ¬ Composed.Loops u)
      (emit : Output.Named u (s.pos+1) s.output.arithmetic rows) (state : Output.Flow s.output rows b) :
      Step path lines mask fs s ⟨s.pos,s.pos+1,.instance_ u,rows⟩ ⟨s.pos+1,b,true,s.books⟩
  | repeated (at_ : route mask lines s.pos = .instance_)
      (call : Declared.Document (Declared.UseSpec fs false) path lines[s.pos]! (s.pos+1) u)
      (loops : Composed.Loops u) (indexed : s.books.advance path s.output.rows = .ok books)
      (emit : Composed.Expanded books.codes u (s.pos+1) s.output.arithmetic rows) (state : Output.Flow s.output rows b) :
      Step path lines mask fs s ⟨s.pos,s.pos+1,.repeated u,rows⟩ ⟨s.pos+1,b,true,books⟩
  | iteration (at_ : route mask lines s.pos = .iteration)
      (indexed : s.books.advance path s.output.rows = .ok books)
      (family : Iteration books.codes path (copy lines s.pos) f)
      (body : Body lines (s.pos+1) part)
      (made : Composed.Built books.codes path fs (masked mask) ⟨f,part⟩ s.output.arithmetic buf) :
      Step path lines mask fs s ⟨s.pos,part.stop,.iteration,((enclose (copy lines s.pos) buf).selectMode (s.pos+1) s.output.arithmetic).rows.toList⟩
        ⟨part.stop,(let done := (enclose (copy lines s.pos) buf).selectMode (s.pos+1) s.output.arithmetic
          {done with rows := s.output.rows ++ done.rows}),true,books⟩
  | selection (at_ : route mask lines s.pos = .selection)
      (block : Block path lines s.pos b) (plain : ¬ Composed.Needed (masked mask) b)
      (emit : Output.Selection path b rows) (state : Output.Flow s.output rows buf) :
      Step path lines mask fs s ⟨s.pos,b.body.stop,.selection b,rows ++ Output.marks (s.pos+1) buf.arithmetic s.output.arithmetic⟩
        ⟨b.body.stop,buf.selectMode (s.pos+1) s.output.arithmetic,true,s.books⟩
  | instances (at_ : route mask lines s.pos = .selection)
      (block : Block path lines s.pos b) (nested : Composed.Needed (masked mask) b)
      (indexed : s.books.advance path s.output.rows = .ok books)
      (made : Composed.Built books.codes path fs (masked mask) b s.output.arithmetic buf) :
      Step path lines mask fs s ⟨s.pos,b.body.stop,.instances b,(buf.selectMode (s.pos+1) s.output.arithmetic).rows.toList⟩
        ⟨b.body.stop,(let done := buf.selectMode (s.pos+1) s.output.arithmetic
          {done with rows := s.output.rows ++ done.rows}),true,books⟩
  | assembly (at_ : route mask lines s.pos = .literal) (picked : leafEnd? lines s.pos = some stop)
      (indexed : s.books.advance path s.output.rows = .ok books)
      (emits : Staged.Output (leafUse path lines s.pos stop books.codes) "" rows) :
      Step path lines mask fs s ⟨s.pos,stop,.assembly,rows⟩ ⟨stop,append s.output rows,true,books⟩
  | literal (at_ : route mask lines s.pos = .literal) (plain : leafEnd? lines s.pos = none) (state : Output.Flow s.output [copy lines s.pos] b) :
      Step path lines mask fs s ⟨s.pos,s.pos+1,.literal,[copy lines s.pos]⟩ ⟨s.pos+1,b,s.expanded,s.books⟩

/-- A projection event carries a derivation of its rows and any requested lookup. -/
theorem Step.projected (step : Step path lines mask fs s e t) (cause : e.cause = .project) :
    Projection.Expansion path lines s.pos s.output.rows fs s.books t.books e.stop e.rows := by
  cases step <;> try contradiction
  exact Projection.expanded (by assumption)

theorem Step.span (h : Step path lines mask fs s e t) : e.first = s.pos ∧ e.stop = t.pos := by
  cases h <;> exact ⟨rfl,rfl⟩

theorem Step.written (h : Step path lines mask fs s e t) :
    t.output.rows.toList = s.output.rows.toList ++ e.rows := by
  cases h with
  | hidden | lookup | project | iteration | definition | instances | assembly => simp [append]
  | instance_ _ _ _ _ flow | repeated _ _ _ _ _ flow | literal _ _ flow => exact flow.1
  | selection _ _ _ _ flow => exact (flow.append (Output.switch_flow ..)).1

/-- Loop events restore the incoming mode in both the buffer and the emitted text. -/
theorem Step.restored (h : Step path lines mask fs s e t)
    (loop : match e.cause with | .selection _ | .instances _ | .iteration => True | _ => False) :
    t.output.arithmetic = s.output.arithmetic ∧ Output.current s.output.arithmetic e.rows s.output.arithmetic := by
  cases h with
  | selection _ _ _ _ flow =>
    have closed := flow.append (Output.switch_flow _ (s.pos+1) s.output.arithmetic)
    exact ⟨Output.switch_mode .., by simpa only [Output.switch_mode] using closed.2⟩
  | iteration _ _ _ _ made =>
    dsimp only
    rw [Output.switch_mode,(Output.switch_flow ..).1]
    have flow := enclose_flow (copy lines s.pos) _ made.2
    have closed := flow.append (Output.switch_flow _ (s.pos+1) s.output.arithmetic)
    exact ⟨rfl, by simpa only [Output.switch_mode] using closed.2⟩
  | instances _ _ _ _ made =>
    dsimp only
    rw [Output.switch_mode,(Output.switch_flow ..).1]
    have flow : Output.Flow {arithmetic:=s.output.arithmetic} _ _ := ⟨rfl,made.2⟩
    have closed := flow.append (Output.switch_flow _ (s.pos+1) s.output.arithmetic)
    exact ⟨rfl, by simpa only [Output.switch_mode] using closed.2⟩
  | _ => contradiction

theorem Step.expanded (h : Step path lines mask fs s e t) : t.expanded = (s.expanded || e.cause.changed) := by
  cases h <;> simp [Cause.changed]

theorem Step.forward (h : Step path lines mask fs s e t) (live : s.pos < lines.size) :
    s.pos < t.pos ∧ t.pos ≤ lines.size := by
  cases h with
  | selection _ block | instances _ block => obtain ⟨_,_,_⟩ := block.bounds live; dsimp only; omega
  | iteration _ _ _ body _ => obtain ⟨_,_,_⟩ := body.bounds; dsimp only; omega
  | @project group _ _ => exact group.progress
  | assembly _ picked => exact Staged.leaf_span live picked
  | definition _ extent =>
    have := extent.order
    have := extent.within (show s.pos+1 ≤ lines.size by omega)
    dsimp only; omega
  | _ => dsimp only; omega

end Pass

end ViveProofs.Parser.Family
