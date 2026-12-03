-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Mode.Candidate
import ViveProofs.Parser.Family.Mode.Last

/-! Syntactic rule for the state inherited by the declaration
    following a static selection. The last pair in source order
    whose substituted text is a directive determines the mode. -/
namespace ViveProofs.Parser.Family
open Vive.Source (WordArithmetic)
open Vive.Surface.Frame (arithmeticMode? StaticBlock)
open Vive.Surface.Frame.Substitution (environment text)
open Vive.Surface.Frame.StaticBlock (candidate directives)

namespace Mode

def Switch (b : StaticBlock) (values : Array String) (line : String) (mode : WordArithmetic) :=
  Selects (String.mk (rendered (environment b.family.names values) (line.toList.drop b.body.indent))) mode

def Selected (b : StaticBlock) := LastPair b.family.rows b.body.rows (Switch b)

private def mode? (names vals : Array String) (row : String) :=
  arithmeticMode? (text row (environment names vals)).toSubstring

private def filter (b : StaticBlock) (s : String) :=
  let row := s.drop b.body.indent
  if candidate b.family.names row then some row else none

private def read (b : StaticBlock) (vals : Array String) (line : String) := mode? b.family.names vals (line.drop b.body.indent)

private theorem switch_iff : read b vs s = some mode ↔ Switch b vs s mode := by
  rw [read,mode?,selects_iff,text_eq]
  unfold Switch
  rw [show (s.drop b.body.indent).toList = s.toList.drop b.body.indent from Text.drop_eq _ _]

private theorem key (b : StaticBlock) (vs line) : (filter b line).bind (mode? b.family.names vs) = read b vs line := by
  unfold filter read
  dsimp only
  split
  · rfl
  next skip =>
    cases got : mode? b.family.names vs (line.drop b.body.indent) with
    | none => rfl
    | some _ => exact (skip (candidate_of_emission got)).elim

private theorem rows (b : StaticBlock) (vs : Array String) :
    b.directives.findSomeRev? (mode? b.family.names vs) = b.body.rows.findSomeRev? (read b vs) := by
  change (b.body.rows.filterMap (filter b)).findSomeRev? _ = _
  rw [←Array.back?_filterMap,Array.filterMap_filterMap]
  simp only [key,Array.back?_filterMap]

private theorem unfiltered (b : StaticBlock) :
    b.arithmetic? = b.family.rows.findSomeRev? (fun vs => b.body.rows.findSomeRev? (read b vs)) := by
  simp only [←rows]
  unfold StaticBlock.arithmetic?
  dsimp only
  split
  next empty =>
    have : b.directives = #[] := by simpa using empty
    symm; simp [this]
  next => rfl

theorem selected_iff {b : StaticBlock} : b.arithmetic? = some mode ↔ Selected b mode := by
  rw [unfiltered]
  exact lastPair_iff fun _ _ _ => switch_iff

private theorem absent {x : Option α} : x = none ↔ ∀ v, ¬x = some v := by
  cases x <;> simp

theorem absent_iff {b : StaticBlock} :
    b.arithmetic? = none ↔ ∀ vs ∈ b.family.rows, ∀ line ∈ b.body.rows, ∀ mode, ¬Switch b vs line mode := by
  rw [unfiltered]
  simp only [Array.findSomeRev?_eq_findSome?_reverse,Array.findSome?_eq_none_iff,Array.mem_reverse,←switch_iff]
  simp only [absent]

end Mode

end ViveProofs.Parser.Family
