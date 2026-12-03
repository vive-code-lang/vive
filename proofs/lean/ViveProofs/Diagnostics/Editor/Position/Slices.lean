-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Reached
import ViveProofs.Diagnostics.Editor.Position.Point

/-! The bytes before and after an incoming position agree with the scalar-level cut for every position. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

private theorem past (s : String) (p : String.Pos) (le : p.byteIdx ≥ s.endPos.byteIdx) : s.extract p s.endPos = "" := by
  unfold String.extract
  dsimp only
  rw [if_pos le]

private theorem pieces {s : String} {cut : Cut} (source : s.toList = cut.left ++ cut.right) (fits : Fits cut 0 pos) :
    s.extract 0 pos = String.mk cut.left ∧ s.extract pos s.endPos = String.mk cut.right := by
  have h : Suffix s 0 (cut.left ++ cut.right) := source ▸ Suffix.start s
  obtain ⟨pad,rfl,limit⟩ := fits
  refine ⟨h.extract_pad limit,?_⟩
  have last : s.endPos = ⟨0 + width cut.left + width cut.right⟩ := by
    exact congrArg String.Pos.mk (by simpa [Nat.add_assoc] using h.size)
  rcases limit with rfl | no
  · rw [last,Nat.add_zero]
    apply Suffix.extract (ys := [])
    simpa using h.advance
  · have le : s.endPos.byteIdx ≤ 0 + width cut.left + pad := by rw [last,no]; simp
    rw [past _ _ le,no]

theorem slices (s : String) (p : Lean.Lsp.Position) :
    let pos := Document.offset (Document.fileMap s) p
    let cut := divide s.toList p
    s.extract 0 pos = String.mk cut.left ∧ s.extract pos s.endPos = String.mk cut.right :=
  pieces (divide_join ..) (reached_at ..)

/-- Scalar boundaries are exact, including the boundary at EOF. -/
theorem divide_point (front tail : List Char) : divide (front ++ tail) (point front) = ⟨front,tail⟩ := by
  let s := String.mk (front ++ tail)
  let p := point front
  have exact_ := inverted (text := s) (prefix_ := front) (rest := tail) rfl
  have fit : Fits ⟨front,tail⟩ 0 (Document.offset (Document.fileMap s) p) := ⟨0,by simpa using exact_,.inl rfl⟩
  have expected := pieces (s := s) rfl fit
  have actual := slices s p
  have a := String.mk.inj (actual.1.symm.trans expected.1)
  have b := String.mk.inj (actual.2.symm.trans expected.2)
  change Cut.mk (divide s.toList p).left (divide s.toList p).right = _
  rw [a,b]


end Position

end ViveProofs.Diagnostics.Editor
