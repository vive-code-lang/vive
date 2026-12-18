-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Render

/-! The complete segment plan covers indentation, the interpolation
    marker and the lexical assembly payload. It reconstructs every
    authored scalar and determines the generated row and column map. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (RowOrigin ExpandedRow expandLine)
open Vive.Surface.Frame.Substitution (Bindings)
open Diagnostics.Substitution (Segment emit append plan)

namespace Assembly

def opening (row : String) (indent : Nat) (pad : String) : List Segment :=
  [⟨(spaces row).take indent,some pad⟩,⟨(spaces row).drop indent,none⟩,⟨mark,some "|"⟩]

private theorem begin_ :
    (opening row indent pad).foldl emit ⟨"",o⟩ = initial o row indent pad := by
  simp [opening,emit,initial,mark]

inductive Plan (file : String) (origin : RowOrigin) (row : String) (indent : Nat) (env : Bindings) (pad : String) (digits : Bool) : List Segment → List Segment → Prop
  | regular (plain : PlainRow row) : Plan file origin row indent env pad digits (plan row (min indent (spaces row).length) env pad origin digits) []
  | interpolated (payload : Payload row raw) (parts : Parts false file origin.number env (column row) raw (.ok ps)) :
      Plan file origin row indent env pad digits (opening row indent pad ++ ps) ps

theorem Plan.source (h : Plan file origin row indent env pad digits p payload) : p.flatMap Segment.original = row.toList := by
  cases h with
  | regular _ => exact Diagnostics.Substitution.originals ..
  | interpolated src parts =>
    rw [List.flatMap_append,parts.source.1,src.source]
    simp [opening,←List.append_assoc]

def Rendered (file : String) (origin : RowOrigin) (row : String) (indent : Nat) (env : Bindings) (pad : String) (digits : Bool) (out : ExpandedRow) :=
  ∃ p payload, Plan file origin row indent env pad digits p payload ∧ out = p.foldl emit ⟨"",origin⟩

theorem rendered_iff :
    expandLine file origin row indent env pad digits = .ok out ↔ Rendered file origin row indent env pad digits out := by
  rw [expandLine_iff]
  constructor
  · intro run
    generalize ok : Except.ok out = res at run
    cases run with
    | ordinary plain => exact ⟨_,[],.regular plain,Except.ok.inj ok⟩
    | @assembly raw result payload trace =>
      cases result with
      | error _ => contradiction
      | ok segs =>
        refine ⟨_,segs,.interpolated payload trace,?_⟩
        rw [List.foldl_append,begin_]
        exact Except.ok.inj ok
  · rintro ⟨segs,_,h,rfl⟩
    cases h with
    | regular plain => exact .ordinary plain
    | interpolated payload trace =>
      rw [List.foldl_append,begin_]
      exact .assembly payload trace

theorem Plan.rendered (p : Plan file o row indent env pad digits ps payload) :
    ∃ out, Rendered file o row indent env pad digits out := ⟨_,ps,payload,p,rfl⟩

theorem origin (h : expandLine file o row indent env pad digits = .ok out) :
    out.origin.file = o.file ∧ out.origin.number = o.number := by
  obtain ⟨ps,payload,_,rfl⟩ := rendered_iff.mp h
  exact Diagnostics.Substitution.fold_file ps ⟨"",o⟩

open Vive.Surface (failAt Site)
open Vive.Surface.Frame (expandIn rowIssues)

abbrev numbered (w : Option Vive.Surface.Frame.WorkerRow) :=
  (w.bind (·.schema?)).isSome || w.any (·.instruction)

/-- A row keeps its complete lexical plan. A deferred check adds
    occurrence metadata only. An immediate failure names its column. -/
inductive Issued (delay : Unit → Bool) (file : String) (o : RowOrigin) (row : String)
    (indent : Nat) (env : Bindings) (pad : String) (worker? : Option Vive.Surface.Frame.WorkerRow) : Except String ExpandedRow → Prop
  | scan (failure : Outcome file o row indent env pad (numbered worker?) (.error msg)) :
      Issued delay file o row indent env pad worker? (.error msg)
  | invalid (plan : Rendered file o row indent env pad (numbered worker?) raw)
      (check : rowIssues delay file row raw (worker?.bind (·.schema?)) = .error issue) :
      Issued delay file o row indent env pad worker? (issue.problem file o.number)
  | valid (plan : Rendered file o row indent env pad (numbered worker?) raw)
      (check : rowIssues delay file row raw (worker?.bind (·.schema?)) = .ok notes) :
      Issued delay file o row indent env pad worker? (.ok (raw.annotate notes))

theorem issued_iff : expandIn delay file o row indent env pad worker? = result ↔
    Issued delay file o row indent env pad worker? result := by
  unfold expandIn
  dsimp only
  constructor
  · intro run
    cases read : expandLine file o row indent env pad (numbered worker?) with
    | error msg => rw [read] at run; cases run; exact .scan (expandLine_iff.mp read)
    | ok raw =>
      simp only [read,bind,Except.bind] at run
      cases check : rowIssues delay file row raw (worker?.bind (·.schema?)) with
      | error col => rw [check] at run; cases run; exact .invalid (rendered_iff.mp read) check
      | ok notes => rw [check] at run; cases run; exact .valid (rendered_iff.mp read) check
  · intro h
    cases h with
    | scan bad => rw [expandLine_iff.mpr bad]; rfl
    | invalid plan check => simp only [rendered_iff.mpr plan,bind,Except.bind,check]
    | valid plan check => simp only [rendered_iff.mpr plan,bind,Except.bind,check]; rfl

theorem Issued.origin (h : Issued delay file o row indent env pad worker? (.ok out)) :
    out.origin.file = o.file ∧ out.origin.number = o.number := by
  cases h with
  | @valid raw notes plan _ =>
    have mapped := Assembly.origin (rendered_iff.mpr plan)
    cases notes <;> exact mapped

def Refused (file : String) (line : Nat) (env : Bindings) (src : List Char) (msg : String) :=
  Refusal file line env 1 src msg ∨ ∃ issue : Vive.Surface.Frame.RowIssue, issue.problem file line = .error msg

theorem refused (bad : expandIn delay file o row indent env pad worker? = .error msg) :
    Refused file o.number env row.toList msg := by
  have run := issued_iff.mp bad
  generalize e : Except.error msg = result at run
  cases run with
  | scan h => cases e; exact Or.inl (failure (expandLine_iff.mpr h))
  | @invalid raw col _ _ => exact Or.inr ⟨col,e.symm⟩
  | valid _ _ => contradiction

end Assembly

end ViveProofs.Parser.Family
