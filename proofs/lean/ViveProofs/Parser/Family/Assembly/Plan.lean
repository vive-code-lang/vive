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

inductive Plan (file : String) (origin : RowOrigin) (row : String) (indent : Nat) (env : Bindings) (pad : String) : List Segment → Prop
  | regular (plain : PlainRow row) : Plan file origin row indent env pad (plan row (min indent (spaces row).length) env pad origin)
  | interpolated (payload : Payload row raw) (parts : Parts false file origin.number env (column row) raw (.ok ps)) :
      Plan file origin row indent env pad (opening row indent pad ++ ps)

theorem Plan.source (h : Plan file origin row indent env pad p) : p.flatMap Segment.original = row.toList := by
  cases h with
  | regular _ => exact Diagnostics.Substitution.originals ..
  | interpolated src parts =>
    rw [List.flatMap_append,parts.source.1,src.source]
    simp [opening,←List.append_assoc]

def Rendered (file : String) (origin : RowOrigin) (row : String) (indent : Nat) (env : Bindings) (pad : String) (out : ExpandedRow) :=
  ∃ p, Plan file origin row indent env pad p ∧ out = p.foldl emit ⟨"",origin⟩

theorem rendered_iff :
    expandLine file origin row indent env pad = .ok out ↔ Rendered file origin row indent env pad out := by
  rw [expandLine_iff]
  constructor
  · intro run
    generalize ok : Except.ok out = res at run
    cases run with
    | ordinary plain => exact ⟨_,.regular plain,Except.ok.inj ok⟩
    | @assembly raw result payload trace =>
      cases result with
      | error _ => contradiction
      | ok segs =>
        refine ⟨_,.interpolated payload trace,?_⟩
        rw [List.foldl_append,begin_]
        exact Except.ok.inj ok
  · rintro ⟨segs,h,rfl⟩
    cases h with
    | regular plain => exact .ordinary plain
    | interpolated payload trace =>
      rw [List.foldl_append,begin_]
      exact .assembly payload trace

theorem origin (h : expandLine file o row indent env pad = .ok out) :
    out.origin.file = o.file ∧ out.origin.number = o.number := by
  rw [expandLine_iff] at h
  generalize ok : Except.ok out = res at h
  cases h with
  | ordinary _ => cases ok; exact Diagnostics.Substitution.fold_file _ _
  | @assembly _ result _ _ =>
    cases result with
    | error _ => contradiction
    | ok segs =>
      cases ok
      exact Diagnostics.Substitution.fold_file _ _

open Vive.Surface (failAt Site)
open Vive.Surface.Frame (expandIn issueNames)

/-- A row keeps its complete lexical plan. A deferred check adds
    occurrence metadata only. An immediate failure names its column. -/
inductive Issued (delay : Unit → Bool) (file : String) (o : RowOrigin) (row : String)
    (indent : Nat) (env : Bindings) (pad : String) : Except String ExpandedRow → Prop
  | scan (failure : Outcome file o row indent env pad (.error msg)) :
      Issued delay file o row indent env pad (.error msg)
  | invalid (plan : Rendered file o row indent env pad raw)
      (check : issueNames delay file row raw = .error col) :
      Issued delay file o row indent env pad
        (failAt file (Site.atPosition o.number col) "S_SYNTAX" "joined inputs must form one name")
  | valid (plan : Rendered file o row indent env pad raw)
      (check : issueNames delay file row raw = .ok notes) :
      Issued delay file o row indent env pad (.ok (raw.annotate notes))

theorem issued_iff : expandIn delay file o row indent env pad = result ↔
    Issued delay file o row indent env pad result := by
  unfold expandIn
  constructor
  · intro run
    cases read : expandLine file o row indent env pad with
    | error msg => rw [read] at run; cases run; exact .scan (expandLine_iff.mp read)
    | ok raw =>
      simp only [read,bind,Except.bind] at run
      cases check : issueNames delay file row raw with
      | error col => rw [check] at run; cases run; exact .invalid (rendered_iff.mp read) check
      | ok notes => rw [check] at run; cases run; exact .valid (rendered_iff.mp read) check
  · intro h
    cases h with
    | scan bad => rw [expandLine_iff.mpr bad]; rfl
    | invalid plan check => simp only [rendered_iff.mpr plan,bind,Except.bind,check]
    | valid plan check => simp only [rendered_iff.mpr plan,bind,Except.bind,check]; rfl

theorem Issued.origin (h : Issued delay file o row indent env pad (.ok out)) :
    out.origin.file = o.file ∧ out.origin.number = o.number := by
  cases h with
  | @valid raw notes plan _ =>
    have mapped := Assembly.origin (rendered_iff.mpr plan)
    cases notes <;> exact mapped

def Refused (file : String) (line : Nat) (env : Bindings) (src : List Char) (msg : String) :=
  Refusal file line env 1 src msg ∨ ∃ col, failAt file (Site.atPosition line col) "S_SYNTAX" "joined inputs must form one name" =
    (.error msg : Except String ExpandedRow)

theorem refused (bad : expandIn delay file o row indent env pad = .error msg) :
    Refused file o.number env row.toList msg := by
  have run := issued_iff.mp bad
  generalize e : Except.error msg = result at run
  cases run with
  | scan h => cases e; exact Or.inl (failure (expandLine_iff.mpr h))
  | @invalid raw col _ _ => exact Or.inr ⟨col,e.symm⟩
  | valid _ _ => contradiction

end Assembly

end ViveProofs.Parser.Family
