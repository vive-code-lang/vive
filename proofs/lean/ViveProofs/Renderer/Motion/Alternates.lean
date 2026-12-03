-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Alternates
import ViveProofs.Renderer.Motion.Aliases
import ViveProofs.Renderer.Motion.Affine
import ViveProofs.Renderer.Words.LowBits
import ViveProofs.Renderer.Words.Selection

/-! A private word may replace a narrower mask or a strict
    selection. Equivalence compares the value consumed by the
    assignment. All eager operands have an initialized word. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Words (number)
variable {read : Lookup} {a : Address} {s : Store} {x y : Expr} {v w : UInt64}

private theorem small (h : smallMask x) (value : x.eval read = some (number v)) : v.toNat < 2^32 := by
  cases x with
  | literal ty n =>
    have bound : n < 2^32 := of_decide_eq_true h
    rw [Expr.eval] at value
    split at value
    · have same : n = v.toNat := congrArg Number.val (Option.some.inj value)
      omega
    · cases value
  | _ => cases h

abbrev value (e : Expr) (read : Lookup) := (e.eval read).map Number.val

private theorem narrow (ok : smallMask x ∨ smallMask y)
    (left : x.eval read = some (number v)) (right : y.eval read = some (number w)) :
    value (.binary .band (.cast .u32 x) (.cast .u32 y)) read = value (.binary .band x y) read := by
  have small_ : v.toNat < 2^32 ∨ w.toNat < 2^32 := ok.imp (fun h => small h left) (fun h => small h right)
  have lo : (Expr.binary .band (.cast .u32 x) (.cast .u32 y)).eval read = some ⟨.u32,(v &&& w).toNat⟩ :=
    Words.LowBits.mask left right small_
  have hi : (Expr.binary .band x y).eval read = some (number (v &&& w)) := by
    rw [Expr.eval,left,right]
    exact Words.band v w
  simp [value,lo,hi,number]

private theorem sorted (op : Vive.Core.IR.Cmp) (order : op ≠ .eq) (greater : Bool)
    (left : x.eval read = some (number v)) (right : y.eval read = some (number w)) :
    (Expr.wordExtreme greater x y).eval read =
      (Expr.wordSelect (Vive.Core.Native.ScalarC.Workers.compare op x y)
        (if greater then y else x) (if greater then x else y)).eval read := by
  have test := Words.cmp op left right
  cases greater
  · exact (Words.extreme_eval false order left right).trans (Words.choose_eval test left right).symm
  · exact (Words.extreme_eval true order left right).trans (Words.choose_eval test right left).symm

private theorem select_eval (left : x.eval read = some (number v)) (right : y.eval read = some (number w)) :
    (selection want test x y).eval read = (Expr.wordSelect test x y).eval read := by
  unfold selection
  cases extreme? want with
  | none => rfl
  | some greater =>
    cases greater <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split
    · rename_i h
      rcases h with rfl | rfl
      · exact sorted .lt (by decide) false left right
      · exact sorted .le (by decide) false left right
    · rfl
    · rename_i h
      rcases h with rfl | rfl
      · exact sorted .lt (by decide) true right left
      · exact sorted .le (by decide) true right left
    · rfl

theorem alternative (f : Formula x) (full : Full a s (sources x)) : value (alternate want x) (get a s) = value x (get a s) := by
  cases f with
  | literal | input | signed => rfl
  | shift moves => rcases moves with rfl | rfl <;> rfl
  | binary _ left right =>
    rw [alternate]
    split
    · rename_i h
      cases h.1
      obtain ⟨_,hl⟩ := total (ops := .specified) left (parts full).1
      obtain ⟨_,hr⟩ := total (ops := .specified) right (parts full).2
      exact narrow h.2 hl hr
    · split
      · rename_i eq
        cases eq.1
        cases eq.2
        obtain ⟨v,hl⟩ := total (ops := .specified) left (parts full).1
        have zero : (Expr.literal .u64 0).eval (get a s) = some (number 0) := rfl
        simp only [value,Expr.eval,hl,zero]
        change some _ = (Vive.C.Scalar.binary .add (number v) (number 0)).map _
        rw [Words.add,UInt64.add_zero]
        rfl
      · rfl
  | choose cmp left right yes no =>
    obtain ⟨t,u,v⟩ := arms full
    obtain ⟨_,hl⟩ := total (ops := .specified) left (parts t).1
    obtain ⟨_,hr⟩ := total (ops := .specified) right (parts t).2
    obtain ⟨_,test⟩ := condition cmp hl hr
    obtain ⟨_,hx⟩ := total (ops := .specified) yes u
    obtain ⟨_,hy⟩ := total (ops := .specified) no v
    simp only [value,alternate,select_eval hx hy,ternary test (kind yes u) (kind no v) hx hy,eager test hx hy]

private theorem spelling (ok : Facts n a s) (hit : m ∈ n.saved) :
    value (n.spelling want m) (get a s) = value m.expr (get a s) := by
  unfold Need.spelling
  dsimp only
  split <;> simp only [value,substitute ok]
  exact alternative m.safe (ok.saved _ hit).full

theorem projected (ok : Facts n a s) (hit : m ∈ n.saved) :
    value (n.projection want m) (get a s) = value m.expr (get a s) := by
  cases want with
  | none => exact spelling (want := none) ok hit
  | some e =>
    simp only [Need.projection]
    by_cases same : n.substitute e = m.expr
    · rw [if_pos same,←same]
      simp only [value,substitute ok]
    · rw [if_neg same]
      cases check : equivalent? n m e with
      | none => simp [spelling ok hit]
      | some h => simp [value,equivalent ok h.down (ok.saved _ hit)]

end ViveProofs.Renderer.Motion
