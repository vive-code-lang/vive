-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Runtime.Aligned
import ViveProofs.Renderer.Views.Runtime.Expressions

/-! Evaluate the direct overlap function, including clang's optional
    equality shortcut, for arbitrary constant-detection hints. -/
namespace ViveProofs.Renderer.Views.Runtime
open Vive.C.Scalar Vive.C.Views.Runtime Expected
open Vive.Core.ByteRanges (View overlapOffset)
variable {h : Helpers} {a b : View}

private abbrev local_ (name : String) (x : UInt64) := (Place.name name,number x)
private abbrev values (a b : View) (known : Option Bool) :=
  let v := local_ "y" b.base :: local_ "x" a.base :: pair a b
  match known with
  | none => v
  | some flag => (Place.name "aligned_peers",truth flag)::v

private abbrev out (body : Body) (h : Helpers) (ctx : Bindings) := (body.eval h ctx).map Prod.fst

private theorem offset_eval (a b : View) (k : Option Bool) (ha : a.size ≠ 0) (hb : b.size ≠ 0) :
    out offset h (values a b k) = some (overlapOffset a b) := by
  let ctx := values a b k
  let tail := b.size-1
  let mid := local_ "tail" tail :: ctx
  let width := a.size+tail
  let done := local_ "width" width :: mid
  have m : WordAt h ctx (var "m") b.size := by cases k <;> rfl
  have n : WordAt h mid (var "n") a.size := by cases k <;> rfl
  have t : WordAt h mid (var "tail") tail := rfl
  have w' : WordAt h done (var "width") width := rfl
  have t' : WordAt h done (var "tail") tail := rfl
  have n' : WordAt h done (var "n") a.size := by cases k <;> rfl
  have x' : WordAt h done (var "x") a.base := by cases k <;> rfl
  have y' : WordAt h done (var "y") b.base := by cases k <;> rfl
  unfold out offset
  rw [m.subOne.bind,(n.add t).bind]
  change out (.ret offsetTest) h done = _
  unfold out offsetTest
  rw [((w'.lt n').either (((y'.add t').sub x').lt w')).ret]
  simp [overlapOffset,ha,hb,width,tail]

private theorem peers_eval (a b : View) : TestAt h (values a b none) peers (aligned a b) := by
  let ctx := values a b none
  have n : WordAt h ctx (var "n") a.size := rfl
  have m : WordAt h ctx (var "m") b.size := rfl
  have x : WordAt h ctx (var "x") a.base := rfl
  have y : WordAt h ctx (var "y") b.base := rfl
  exact ((n.eq m).both ((n.band n.subOne).isZero)).both (((x.bor y).band n.subOne).isZero)

private def hint (h : Helpers) (a b : View) := h.known (var "aligned_peers") && aligned a b

private theorem shortcut_eval (a b : View) (ha : a.size ≠ 0) (hb : b.size ≠ 0) :
    out shortcut h (values a b none) = some (if hint h a b then a.base == b.base else overlapOffset a b) := by
  let ctx := values a b (some (aligned a b))
  have x : WordAt h ctx (var "a") a.base := rfl
  have y : WordAt h ctx (var "b") b.base := rfl
  have known : TestAt h ctx (.compileTime (var "aligned_peers")) (h.known (var "aligned_peers")) := TestAt.flag rfl
  have flag : TestAt h ctx (var "aligned_peers") (aligned a b) := TestAt.flag rfl
  have active : TestAt h ctx peersTest (hint h a b) := known.both flag
  unfold out shortcut
  rw [(peers_eval a b).bind,active.branch]
  split
  · rw [(x.eq y).ret]; rfl
  · exact offset_eval a b _ ha hb

/-- The overlap test has defined arithmetic even when a caller later
    rejects an unrepresentable interval during a validity check. -/
theorem overlap_total (clang : Bool) (a b : View) :
    out (overlap clang) h (pair a b) =
      some (if a.size = 0 ∨ b.size = 0 then false
        else if clang && hint h a b then a.base == b.base else overlapOffset a b) := by
  let ctx := pair a b
  have n : WordAt h ctx (var "n") a.size := rfl
  have m : WordAt h ctx (var "m") b.size := rfl
  have x : WordAt h ctx (ptr "a") a.base := WordAt.cast rfl
  have y : WordAt h (local_ "x" a.base::ctx) (ptr "b") b.base := WordAt.cast rfl
  unfold out overlap
  rw [(n.isZero.either m.isZero).branch]
  simp only [Bool.or_eq_true,beq_iff_eq]
  by_cases empty : a.size = 0 ∨ b.size = 0
  · simp only [empty,↓reduceIte]; rfl
  obtain ⟨ha,hb⟩ := not_or.mp empty
  simp only [empty,↓reduceIte]
  rw [x.bind,y.bind]
  cases clang
  · exact offset_eval a b none ha hb
  · exact shortcut_eval a b ha hb

theorem overlap_valid (clang : Bool) (va : Vive.Core.ByteRanges.valid a) (vb : Vive.Core.ByteRanges.valid b) :
    out (overlap clang) h (pair a b) = some (overlapOffset a b) := by
  rw [overlap_total]
  split
  · rename_i empty; simp [overlapOffset,empty]
  · rename_i active
    split
    · rename_i hit
      have chk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2).2
      rw [aligned_eq a b va vb (not_or.mp active).1 chk]
    · rfl

end ViveProofs.Renderer.Views.Runtime
