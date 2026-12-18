-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Prefix
import ViveProofs.Parser.Family.Body.Rows
import ViveProofs.Parser.Family.Assembly.Trace
import ViveProofs.Diagnostics.Substitution
import ViveProofs.Parser.Total.Result

/-! The production row renderer's full result. The ordinary path
    follows its lexical segment plan. An interpolated assembly row
    uses the assembly grammar with its original source column. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (RowOrigin ExpandedRow expandLine)
open Vive.Surface.Frame.Substitution (Bindings)
open Diagnostics.Substitution (Segment emit append plan)
open Text (window)

namespace Assembly

def initial (origin : RowOrigin) (row : String) (indent : Nat) (pad : String) :=
  (append ((ExpandedRow.mk "" origin).replace (min indent (spaces row).length) pad) ((spaces row).drop indent)).replace 2 "|"

def column (row : String) := (spaces row).length + 3

theorem regular_eq (plain : PlainRow row) :
    expandLine file o row indent env pad digits =
      .ok (Vive.Surface.Frame.Substitution.instantiate o row (min indent (spaces row).length) env pad digits) := by
  unfold expandLine
  dsimp only
  have width : row.toSubstring.trimLeft.startPos.byteIdx = (spaces row).length := Body.padding_eq row
  rw [plainRow_iff.mpr plain,width]; rfl

private theorem regular (src : PlainRow row) :
    expandLine path origin row indent env pad digits = .ok ((plan row (min indent (spaces row).length) env pad origin digits).foldl emit ⟨"",origin⟩) := by
  rw [regular_eq src,Diagnostics.Substitution.instantiate_eq]

private theorem explicit (src : Payload row raw) :
    expandLine path origin row indent env pad digits =
      Vive.Surface.Frame.Assembly.scan path row origin.number env ⟨startAt row⟩ ⟨startAt row⟩ (column row)
        (initial origin row indent pad) := by
  unfold expandLine
  dsimp only
  rw [payload_iff.mpr ⟨_,src,rfl⟩]
  dsimp only
  have drop : (String.mk (spaces row)).drop indent = String.mk ((spaces row).drop indent) := String.ext (Text.drop_eq ..)
  rw [padding,drop]; rfl

inductive Outcome (file : String) (o : RowOrigin) (row : String) (indent : Nat) (env : Bindings) (pad : String) (digits : Bool) :
    Except String ExpandedRow → Prop
  | ordinary (plain : PlainRow row) :
      Outcome file o row indent env pad digits (.ok ((plan row (min indent (spaces row).length) env pad o digits).foldl emit ⟨"",o⟩))
  | assembly (payload : Payload row raw) (parts : Parts false file o.number env (column row) raw out) :
      Outcome file o row indent env pad digits (out.map (fun xs => xs.foldl emit (initial o row indent pad)))

theorem expandLine_iff : expandLine file origin row indent env pad digits = result ↔ Outcome file origin row indent env pad digits result := by
  constructor
  · intro h
    cases got : row.toSubstring.trimLeft.dropPrefix? "|>".toSubstring with
    | none =>
      have src := plainRow_iff.mp got
      rw [regular src] at h; rw [←h]; exact .ordinary src
    | some _ =>
      obtain ⟨raw,src,_⟩ := payload_iff.mp got
      rw [explicit src,scan_iff src.input] at h
      obtain ⟨pieces,ps,rfl⟩ := h
      exact .assembly src ps
  · intro h
    cases h with
    | ordinary plain => exact regular plain
    | assembly src ps => rw [explicit src,scan_iff src.input]; exact ⟨_,ps,rfl⟩

theorem failure (bad : expandLine file origin row indent env pad digits = .error msg) :
    Refusal file origin.number env 1 row.toList msg := by
  have run := expandLine_iff.mp bad
  generalize h : Except.error msg = result at run
  cases run with
  | ordinary _ => contradiction
  | @assembly raw tail src ps =>
    cases tail with
    | ok _ => contradiction
    | error _ =>
      cases h
      rw [src.source]
      apply Refusal.before
      have pos : 1 + (spaces row ++ mark).length = column row := by simp [mark,column]; omega
      rw [pos]
      exact ps.refusal

theorem checked (path o row indent env pad) : Total.Result path (expandLine path o row indent env pad digits) := by
  cases h : expandLine path o row indent env pad digits with
  | ok _ => trivial
  | error m =>
    obtain ⟨before,_,_,detail,_,_,_,eq⟩ := failure h
    exact ⟨_,"S_SYNTAX",detail,by simp [Total.Code],eq⟩

end Assembly

end ViveProofs.Parser.Family
