-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Schedule

namespace Vive.Core.Loops.Affine

/-- Projected addresses are evaluated on the selected axis pair. With one
    scheduled axis the column is coordinate zero and the row is unused. -/
def Address.atCoordinates (a : Address) (coord origin : Nat → Nat) (hasRow : Bool) : Nat :=
  a.atPoint (coord 0) (coord (if hasRow then 1 else 0)) ((a.base.map origin).getD 0)

private def Inside (hasRow : Bool) (coord : Nat → Nat) (dimensions : Array Dimension) :=
  ∀ axis d count, (if hasRow then 1 else 0) < axis → dimensions[axis]? = some d → d.maximum = some count → coord axis < count

private theorem project_step (t : Term) (a : Access) (coord origin : Nat → Nat) (inside : Inside hasRow coord dimensions)
    (step : Access.projectTerm? dimensions hasRow a t = some b)
    (low : a.address.atCoordinates coord origin hasRow ≤ index)
    (high : index+width ≤ a.address.atCoordinates coord origin hasRow+a.width) :
    let next := index+t.scale*(coord t.axis/t.divisor)
    b.address.atCoordinates coord origin hasRow ≤ next ∧
      next+width ≤ b.address.atCoordinates coord origin hasRow+b.width := by
  by_cases div : t.divisor > 0
  · by_cases row : hasRow && t.axis == 0
    · obtain ⟨isRow,axis⟩ : hasRow = true ∧ t.axis = 0 := by simpa using row
      by_cases fresh : a.address.row = 0
      · simp [Access.projectTerm?,div,row,fresh,guard] at step
        subst b
        have moved : ({a.address with row := t.scale,rowDivisor := t.divisor}).atCoordinates coord origin hasRow =
            a.address.atCoordinates coord origin hasRow+t.scale*(coord t.axis/t.divisor) := by
          simp [Address.atCoordinates,Address.atPoint,fresh,axis]
          omega
        dsimp only
        rw [moved]
        exact ⟨by omega,by omega⟩
      · simp [Access.projectTerm?,div,row,fresh,guard] at step
        cases step
    · by_cases col : t.axis = (if hasRow then 1 else 0)
      · by_cases fresh : a.address.column = 0
        · simp [Access.projectTerm?,div,row,col,fresh,guard] at step
          subst b
          have moved : ({a.address with column := t.scale,columnDivisor := t.divisor}).atCoordinates coord origin hasRow =
              a.address.atCoordinates coord origin hasRow+t.scale*(coord t.axis/t.divisor) := by
            simp [Address.atCoordinates,Address.atPoint,fresh,col]
            omega
          dsimp only
          rw [moved]
          exact ⟨by omega,by omega⟩
        · simp [Access.projectTerm?,div,row,col,fresh,guard] at step
          cases step
      · cases atDim : dimensions[t.axis]? with
        | none => simp [Access.projectTerm?,div,row,col,guard,atDim] at step
        | some d =>
          cases maxAt : d.maximum with
          | none => simp [Access.projectTerm?,div,row,col,guard,atDim,maxAt] at step
          | some count =>
            simp [Access.projectTerm?,div,row,col,guard,atDim,maxAt] at step
            subst b
            have later : (if hasRow then 1 else 0) < t.axis := by
              cases hasRow <;> simp at row col ⊢ <;> omega
            have atAxis := inside t.axis d count later atDim maxAt
            have quotient : coord t.axis / t.divisor ≤ (count-1)/t.divisor :=
              (Nat.le_div_iff_mul_le div).mpr (Nat.le_trans (Nat.div_mul_le_self ..) (by omega))
            have fits := Nat.mul_le_mul_left t.scale quotient
            dsimp only
            exact ⟨by omega,by omega⟩
  · simp [Access.projectTerm?,div,guard] at step
    cases step

private theorem project_fold (terms : List Term) (a : Access) (coord origin : Nat → Nat)
    (inside : Inside hasRow coord dimensions)
    (projected : terms.foldlM (Access.projectTerm? dimensions hasRow) a = some b)
    (low : a.address.atCoordinates coord origin hasRow ≤ index)
    (high : index+width ≤ a.address.atCoordinates coord origin hasRow+a.width) :
    let final := terms.foldl (fun n t => n+t.scale*(coord t.axis/t.divisor)) index
    b.address.atCoordinates coord origin hasRow ≤ final ∧
      final+width ≤ b.address.atCoordinates coord origin hasRow+b.width := by
  induction terms generalizing a index with
  | nil => cases projected; exact ⟨low,high⟩
  | cons t ts ih =>
    cases step : Access.projectTerm? dimensions hasRow a t with
    | none => simp [List.foldlM,step] at projected
    | some c =>
      have next := project_step t a coord origin inside step low high
      exact ih c (by simpa [List.foldlM,step] using projected) next.1 next.2

/-- Every concrete byte of an arbitrary-rank source access belongs to the
    two-coordinate interval supplied to the dependence solver. This includes
    floored coordinates, frame origins and preserved inner reduction axes. -/
theorem Relation.project_covers_inner (r : Relation) (coord origin : Nat → Nat)
    (inside : ∀ axis d count, (if hasRow then 1 else 0) < axis → dimensions[axis]? = some d → d.maximum = some count → coord axis < count)
    (projected : r.project? dimensions hasRow = some a) :
    a.address.atCoordinates coord origin hasRow ≤ r.index.eval coord origin ∧
      r.index.eval coord origin+r.width ≤ a.address.atCoordinates coord origin hasRow+a.width := by
  apply project_fold r.index.terms _ coord origin inside projected
  · simp [Address.atCoordinates,Address.atPoint]
  · simp [Address.atCoordinates,Address.atPoint]

theorem Relation.project_covers (r : Relation) (coord origin : Nat → Nat)
    (inside : ∀ axis d count, dimensions[axis]? = some d → d.maximum = some count → coord axis < count)
    (projected : r.project? dimensions hasRow = some a) :
    a.address.atCoordinates coord origin hasRow ≤ r.index.eval coord origin ∧
      r.index.eval coord origin+r.width ≤ a.address.atCoordinates coord origin hasRow+a.width :=
  r.project_covers_inner coord origin (fun i d k _ => inside i d k) projected

/-- The solver can establish either physical order of the envelopes. That
    same order separates every enclosed pair of full-rank source accesses. -/
theorem Relation.disjoint_of_projections (left right : Relation) (lc rc origin : Nat → Nat)
    (leftInside : ∀ axis d n, dimensions[axis]? = some d → d.maximum = some n → lc axis < n)
    (rightInside : ∀ axis d n, dimensions[axis]? = some d → d.maximum = some n → rc axis < n)
    (l : left.project? dimensions hasRow = some a) (r : right.project? dimensions hasRow = some b)
    (separated : a.address.atCoordinates lc origin hasRow+a.width ≤ b.address.atCoordinates rc origin hasRow ∨
      b.address.atCoordinates rc origin hasRow+b.width ≤ a.address.atCoordinates lc origin hasRow) :
    left.index.eval lc origin+left.width ≤ right.index.eval rc origin ∨
      right.index.eval rc origin+right.width ≤ left.index.eval lc origin := by
  have le := left.project_covers lc origin leftInside l
  have re := right.project_covers rc origin rightInside r
  rcases separated with h | h
  · exact .inl (Nat.le_trans le.2 (Nat.le_trans h re.1))
  · exact .inr (Nat.le_trans re.2 (Nat.le_trans h le.1))

end Vive.Core.Loops.Affine
