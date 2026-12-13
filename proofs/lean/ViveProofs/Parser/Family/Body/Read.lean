-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Body.Indent

/-! Read a declaration family's entire physical body. The specified
    outcome includes the blank-body and indentation diagnostics. -/
namespace ViveProofs.Parser.Family
open Vive.Surface Vive.Surface.Frame
open Vive.Surface.Frame.FamilyBody (limit content padding visible)

def Body (lines : Array String) (first : Nat) (body : FamilyBody) :=
  let part := lines.extract first body.stop
  body.first = first ∧ Body.Extent lines first body.stop ∧ Body.Indent part body.indent ∧
    body.rows = part.map (visible body.indent)

namespace Body

open Vive.Surface.Frame.FamilyBody (group groupEnd)
open Vive.Source.Rows (nesting)

inductive Group (lines : Array String) : Nat → Nat → Nat → Prop where
  | eof (past : lines.size ≤ i) : Group lines i d i
  | done (live : i < lines.size) (closed : nesting lines[i].toSubstring d = 0) : Group lines i d (i+1)
  | more (live : i < lines.size) (open_ : nesting lines[i].toSubstring d ≠ 0)
      (tail : Group lines (i+1) (nesting lines[i].toSubstring d) stop) : Group lines i d stop

theorem groupEnd_iff : groupEnd lines i d = n ↔ Group lines i d n := by
  constructor
  · intro found
    rw [groupEnd] at found
    split at found
    · rename_i live
      dsimp only at found
      split at found
      · rename_i closed; cases found; exact .done live (eq_of_beq closed)
      · rename_i open_
        exact .more live (mt beq_iff_eq.mpr open_) (groupEnd_iff.mp found)
    · rename_i past; cases found; exact .eof (by omega)
  · intro h
    induction h with
    | eof past => rw [groupEnd,dif_neg (by omega)]
    | done live closed => rw [groupEnd,dif_pos live]; simp [closed]
    | more live open_ tail ih => rw [groupEnd,dif_pos live]; simpa [open_] using ih
termination_by lines.size-i

theorem group_text (live : i < lines.size) :
    (group lines i).2 = String.intercalate "\n" (lines.extract i (groupEnd lines i)).toList := by
  unfold group
  dsimp only
  split
  · rename_i one
    have inside : i < lines.toList.length := live
    rw [eq_of_beq one,Array.toList_extract,List.extract,List.drop_eq_getElem_cons inside]
    rw [Nat.add_sub_cancel_left,getElem!_pos lines i live]; rfl
  · rfl

inductive Outcome (path : String) (lines : Array String) (first : Nat) : Except String FamilyBody → Prop
  | empty (extent : Extent lines first stop) (none_ : ∀ row ∈ lines.extract first stop, ¬content row) :
      Outcome path lines first (failAt path (Site.atPosition (first+1) 1) "S_SYNTAX" "empty declaration family")
  | uneven (extent : Extent lines first stop) (head : Leading (lines.extract first stop) row)
      (bad : Deficit (lines.extract first stop) (padding row) j) :
      Outcome path lines first (failAt path (Site.atPosition (first+1+j) 1) "S_SYNTAX" "inconsistent family indentation")
  | ok (body : Body lines first b) : Outcome path lines first (.ok b)

theorem Outcome.run (h : Outcome path lines first result) : FamilyBody.read path lines first = result := by
  unfold FamilyBody.read
  cases h with
  | empty extent none_ => simp [limit_iff.mpr extent,Array.find?_eq_none.mpr none_]
  | uneven extent head bad =>
    have broken := deficit_iff.mpr bad
    unfold short at broken
    simp only [limit_iff.mpr extent,leading_iff.mpr head,broken]; rfl
  | @ok b h =>
    obtain ⟨start,extent,⟨⟨_,head,eq⟩,fits⟩,rows⟩ := h
    have aligned := fits_iff.mpr fits
    unfold short at aligned
    simp only [limit_iff.mpr extent,leading_iff.mpr head,←eq,aligned,←rows]
    rw [←start]
    rcases b with ⟨first,last,depth,words,⟨raw,rfl⟩⟩
    rfl

private theorem result (path lines first) : Outcome path lines first (FamilyBody.read path lines first) := by
  have bound := limit_extent lines first
  unfold FamilyBody.read
  dsimp only
  cases got : (lines.extract first (limit lines first)).find? content with
  | none => exact .empty bound (Array.find?_eq_none.mp got)
  | some line =>
    have head := leading_iff.mp got
    dsimp only
    cases pos : FamilyBody.firstStart? (lines.extract first (limit lines first)) (fun row => content row && padding row < padding line) with
    | some j => exact .uneven bound head (deficit_iff.mp pos)
    | none => exact .ok ⟨rfl,bound,⟨⟨line,head,rfl⟩,fits_iff.mp pos⟩,rfl⟩

theorem result_iff : FamilyBody.read path lines first = out ↔ Outcome path lines first out :=
  ⟨fun eq => eq ▸ result .., Outcome.run⟩

theorem read_iff : FamilyBody.read path lines first = .ok b ↔ Body lines first b := by
  rw [result_iff]; exact ⟨fun h => by cases h; assumption,Outcome.ok⟩

theorem bounds (h : Body lines first b) : b.first = first ∧ first < b.stop ∧ b.stop ≤ lines.size := by
  obtain ⟨start,extent,depth,_⟩ := h
  have present := depth.nonempty
  rw [Array.size_extract] at present
  exact ⟨start,by omega,extent.within (by omega)⟩

theorem size (h : Body lines first b) : b.rows.size = b.stop - first := by
  rw [h.2.2.2,Array.size_map,Array.size_extract_of_le h.bounds.2.2]

end Body

end ViveProofs.Parser.Family
