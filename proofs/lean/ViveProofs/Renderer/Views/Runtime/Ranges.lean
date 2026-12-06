-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Runtime.Expressions

namespace ViveProofs.Renderer.Views.Runtime
open Vive.C.Scalar Vive.C.Views.Runtime Expected
open Vive.Core.ByteRanges (View)
variable {h : Helpers}

private theorem len : WordAt h (inputs a) (var "len") a.size := rfl
private theorem data : WordAt h (inputs a) (var "data") a.base := rfl

theorem validity (a : View) : valid.eval h (inputs a) = some (Vive.Core.ByteRanges.valid a,inputs a) := by
  have room : WordAt h (inputs a) (.binary .sub zero (ptr "data")) (Elements.capacity a.base) := by
    unfold WordAt
    rw [Expr.eval, show (ptr "data").eval (lookup (inputs a)) h = some (number a.base) from data.cast]
    exact Words.sub 0 a.base
  rw [← Elements.bytes]
  exact (len.le room.cast).ret

theorem cached_test (x y : Bounds) : cached.eval h (endpoints x y) =
    some (decide (x.1 ≤ y.2 ∧ y.1 ≤ x.2),endpoints x y) := by
  have a : WordAt h (endpoints x y) (field "a" "first") x.1 := rfl
  have b : WordAt h (endpoints x y) (field "a" "last") x.2 := rfl
  have c : WordAt h (endpoints x y) (field "b" "first") y.1 := rfl
  have d : WordAt h (endpoints x y) (field "b" "last") y.2 := rfl
  simpa [cached] using ((a.le d).both (c.le b)).ret

private def stored (a : View) (pair : Bounds) :=
  (last,number pair.2)::(first,number pair.1)::inputs a

private theorem vacant_range (a : View) :
    vacant.eval h (inputs a) = some (true,stored a (0xffffffffffffffff,0)) := rfl

private theorem opening (a : View) : open_.eval h (inputs a) =
    some (Vive.Core.ByteRanges.opens a,stored a (Vive.Core.ByteRanges.bounds a)) := by
  rw [open_,len.isZero.branch]
  by_cases empty : a.size = 0
  · simpa [empty,Vive.Core.ByteRanges.opens,Vive.Core.ByteRanges.bounds] using vacant_range a
  have neq : (a.size == 0) = false := by simp [empty]
  simp only [neq,Bool.false_eq_true,↓reduceIte,Vive.Core.ByteRanges.opens,Vive.Core.ByteRanges.bounds,empty,Bool.false_or]
  have x : WordAt h (inputs a) (ptr "data") a.base := data.cast
  rw [x.bind]
  let middle := (first,number a.base)::inputs a
  let hi := a.base + (a.size-1)
  have read : WordAt h middle (get first) a.base := rfl
  have count : WordAt h middle (var "len") a.size := rfl
  rw [(read.add count.subOne).bind]
  have lo_ : WordAt h (stored a (a.base,hi)) (get first) a.base := rfl
  have hi_ : WordAt h (stored a (a.base,hi)) (get last) hi := rfl
  exact (lo_.flag.both (lo_.le hi_)).ret

theorem opened (clang : Bool) (a : View) :
    (library clang).opened h a = some (Vive.Core.ByteRanges.opens a,Vive.Core.ByteRanges.bounds a) := by
  rw [Library.opened,show (library clang).open_ = open_ from rfl,opening]
  generalize Vive.Core.ByteRanges.bounds a = b
  change some (_,b.1.toNat.toUInt64,b.2.toNat.toUInt64) = _
  simp

theorem endpoints_test (clang : Bool) (a b : View) :
    (library clang).pair h a b = some (Vive.Core.ByteRanges.boundsOverlap a b) := by
  rw [Library.pair,opened,opened]
  change (do return (← cached.eval h (endpoints (Vive.Core.ByteRanges.bounds a) (Vive.Core.ByteRanges.bounds b))).1) = _
  rw [cached_test]
  rfl

end ViveProofs.Renderer.Views.Runtime
