-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Collection.Publish
import ViveProofs.Parser.Family.Mode.Change
import ViveProofs.Parser.Family.Block.Read

/-! Discovery skips hidden rows and grouped declaration loops.
    It publishes fresh named templates and reads ordinary lines.
    Only a visible directive can change the inherited mode. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.Collection (State visit)
open Vive.Surface.Frame (StaticBlock arithmeticMode?)
open Vive.Surface.Frame.FamilyDirective (selection defines statement)
open Total (Result)

namespace Collection

def Mask (hidden : Std.HashSet Nat) (f : Nat → Prop) := ∀ i, hidden.contains i ↔ f i

/-- Only the selector after the complete binder can request a catalog. -/
theorem needsScope_after (scan : Scanned "" line 1 ts)
    (head : LoopHead false false {path := "",tokens := ts} b c) :
    StaticBlock.needsScope line = (Vive.Surface.Frame.Family.namedSource c.tokenAt.text || Vive.Surface.Frame.Family.Range.computed ts c.pos) := by
  simp [StaticBlock.needsScope, Id.run, scanned_iff.mpr scan, finish_iff.mpr (loopHead_iff.mpr head)]

abbrev Selects (lines : Array String) (i : Nat) := Directive.Selection lines[i]!.toList []

def Kind (row : String) (stmt : Bool) := stmt = true ↔ Directive.Statement row.toList []

private theorem kind_iff : statement row.toSubstring = stmt ↔ Kind row stmt := by
  unfold Kind
  rw [←Directive.statement_row]; cases stmt <;> simp

inductive Visit (path : String) (lines : Array String) (mask : Nat → Prop) (s : State) : List Entry → State → Prop
  | hidden (ignored : mask (s.pos+1)) : Visit path lines mask s [] {s with pos:=s.pos+1}
  | selected (visible : ¬mask (s.pos+1)) (trigger : Selects lines s.pos)
      (body : Block.Capture path lines s.pos ts first ∧ Body.Extent lines first stop) :
      Visit path lines mask s [] {s with pos:=stop}
  | named (visible : ¬mask (s.pos+1)) (ordinary : ¬Selects lines s.pos) (tag : Directive.Defines lines[s.pos]!)
      (kind : Kind lines[s.pos]! stmt) (pub : Publishes path lines stmt s e) :
      Visit path lines mask s [e] (e.insert path s)
  | other (visible : ¬mask (s.pos+1)) (ordinary : ¬Selects lines s.pos) (tag : ¬Directive.Defines lines[s.pos]!)
      (mode : Mode.Change (Mode.Selects lines[s.pos]!) s.arithmetic m) :
      Visit path lines mask s [] {s with pos:=s.pos+1,arithmetic:=m,roles:=s.record lines[s.pos]!}

theorem Visit.run {hidden : Std.HashSet Nat} (h : Visit path lines mask s es t) (live : s.pos < lines.size) (ok : Mask hidden mask) :
    visit path lines hidden s = .ok t := by
  classical
  simp only [visit,pure_bind,ok (s.pos+1),Directive.selection_row,Directive.defines_row]
  cases h with
  | hidden yes => rw [if_pos yes]; rfl
  | selected show_ take_ block =>
    rw [if_neg show_,if_pos take_,(Block.capture_iff live).mpr block.1]
    simp only [bind,Except.bind,pure,Except.pure,Body.limit_iff.mpr block.2]
  | named show_ no define_ kind pub =>
    rw [if_neg show_,if_neg no,if_pos define_,kind_iff.mpr kind]
    exact pub.run
  | other show_ no plain mode =>
    rw [if_neg show_,if_neg no,if_neg plain,Mode.change_row.mpr mode]; rfl

theorem visit_iff (live : s.pos < lines.size) (ok : Mask hidden mask) :
    visit path lines hidden s = .ok t ↔ ∃ es, Visit path lines mask s es t := by
  refine ⟨?_,fun ⟨_,h⟩ => h.run live ok⟩
  intro got
  classical
  simp only [visit,pure_bind,ok (s.pos+1),Directive.selection_row,Directive.defines_row] at got
  split at got
  next ignored => cases got; exact ⟨_,.hidden ignored⟩
  next visible =>
    split at got
    next sel =>
      obtain ⟨⟨ts,first⟩,header,done⟩ := Vive.Core.Result.bind_ok got
      cases done
      exact ⟨_,.selected visible sel ⟨(Block.capture_iff live).mp header, Body.limit_extent ..⟩⟩
    next plain =>
      split at got
      next define_ =>
        obtain ⟨e,h,rfl⟩ := (publish_iff live).mp got
        exact ⟨_,.named visible plain define_ (kind_iff.mp rfl) h⟩
      next other => cases got; exact ⟨_,.other visible plain other (Mode.change_row.mp rfl)⟩

theorem visit_checked (_live : s.pos < lines.size) : Result path (visit path lines hidden s) := by
  unfold visit; split
  · trivial
  · dsimp only; split
    · exact (Block.header_checked ..).bind (by intros; trivial)
    · split
      · exact publish_checked ..
      · trivial

theorem Visit.forward (h : Visit path lines f s es t) (live : s.pos < lines.size) : s.pos < t.pos ∧ t.pos ≤ lines.size := by
  cases h with
  | selected _ _ block =>
    have bounds := block.1.range live
    exact ⟨Nat.lt_of_lt_of_le bounds.1 block.2.order,block.2.within bounds.2⟩
  | named _ _ _ _ pub => obtain ⟨_,_,_⟩ := pub.toDefinition.extent; have := pub.index; dsimp [Entry.insert]; omega
  | hidden _ | other _ _ _ _ => dsimp only; omega

end Collection

end ViveProofs.Parser.Family
