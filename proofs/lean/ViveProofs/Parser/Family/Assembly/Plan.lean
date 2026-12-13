-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Render
import ViveProofs.Parser.Family.Assembly.Aligned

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

private theorem begin_ (h : indent ≤ (spaces row).length) :
    (opening row indent pad).foldl emit ⟨"",o⟩ = initial o row indent pad := by
  simp [opening,emit,initial,mark,Nat.min_eq_left h]

inductive Plan (file : String) (origin : RowOrigin) (row : String) (indent : Nat) (env : Bindings) (pad : String) : List Segment → Prop
  | regular (plain : PlainRow row) : Plan file origin row indent env pad (plan row indent env pad origin.fragment)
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

theorem rendered_iff (aligned_ : Aligned row indent) :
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
        rw [List.foldl_append,begin_ (aligned_ payload.pipe)]
        exact Except.ok.inj ok
  · rintro ⟨segs,h,rfl⟩
    cases h with
    | regular plain => exact .ordinary plain
    | interpolated payload trace =>
      rw [List.foldl_append,begin_ (aligned_ payload.pipe)]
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

end Assembly

end ViveProofs.Parser.Family
