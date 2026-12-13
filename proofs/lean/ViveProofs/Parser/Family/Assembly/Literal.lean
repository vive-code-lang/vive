-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Mapping

/-! An ordinary pipe-marked row is copied literally, with just a
    change of indentation. An explicitly interpolated row still
    starts with a pipe after its indentation. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (RowOrigin ExpandedRow expandLine)
open Vive.Surface.Frame.Substitution (instantiate)
open Diagnostics.Substitution (Segment fold_text)

namespace Assembly

def Pipe (row : String) := ∃ tail, row.toList.dropWhile Char.isWhitespace = '|' :: tail

private theorem white (row : String) (n : Nat) : ∀ c ∈ (spaces row).drop n, c.isWhitespace := by
  intro c mem
  exact List.all_eq_true.mp List.all_takeWhile _ (List.mem_of_mem_drop mem)

theorem Pipe.drop (src : Pipe row) (within : indent ≤ (spaces row).length) : Pipe (row.drop indent) := by
  obtain ⟨tail,mark⟩ := src
  have eq : row.toList = spaces row ++ '|' :: tail := by
    rw [←mark]; exact (List.takeWhile_append_dropWhile ..).symm
  refine ⟨tail,?_⟩
  rw [show (row.drop indent).toList = row.toList.drop indent from Text.drop_eq ..,eq,
    List.drop_append_of_le_length within,List.dropWhile_append_of_pos (white row indent)]
  rfl

theorem pipe_iff (row : String) : row.trimLeft.startsWith "|" ↔ Pipe row := by
  rw [Text.startsWith_iff,Text.trimLeft]; rfl

def literal (origin : RowOrigin) (line : String) (indent : Nat) (pad : String) : ExpandedRow :=
  { (ExpandedRow.mk "" origin).replace indent pad with text := pad ++ line.drop indent }

theorem raw (h : Pipe row) (plain : PlainRow row) :
    expandLine file o row indent env pad = .ok (literal o row (min indent (spaces row).length) pad) := by
  rw [regular_eq plain]
  let n := min indent (spaces row).length
  change Except.ok (instantiate o row n env pad) = .ok (literal o row n pad)
  have bound : n ≤ (spaces row).length := Nat.min_le_right ..
  have extent := congrArg List.length (List.takeWhile_append_dropWhile (p:=Char.isWhitespace) (l:=row.toList))
  rw [List.length_append] at extent
  change n ≤ (row.toList.takeWhile Char.isWhitespace).length at bound
  have removed : row.length - (row.drop n).length = n := by
    change row.data.length - (row.drop n).data.length = _
    rw [Text.drop_eq,List.length_drop]
    change (row.data.takeWhile _).length + _ = row.data.length at extent
    change n ≤ (row.data.takeWhile _).length at bound
    omega
  rw [instantiate,if_pos ((pipe_iff _).mpr (h.drop bound)),removed]
  rfl

theorem marked (payload : Payload row input) (read : expandLine file o row n env "" = .ok r) : Pipe r.text := by
  have h := expandLine_iff.mp read
  generalize done : Except.ok r = out at h
  cases h with
  | ordinary plain => exact (plain _ payload).elim
  | @assembly _ result _ _ =>
    cases result with
    | error _ => contradiction
    | ok segs =>
      cases done
      let tail := segs.flatMap Segment.output
      have eq := fold_text segs (initial o row n "")
      change _ = ((spaces row).drop n ++ ['|']) ++ tail at eq
      refine ⟨tail,?_⟩
      change List.dropWhile _ (List.foldl Diagnostics.Substitution.emit (initial o row n "") segs).text.data = _
      rw [eq,List.append_assoc,List.dropWhile_append_of_pos (white row n)]
      rfl

end Assembly

end ViveProofs.Parser.Family
