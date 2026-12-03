-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Packed.Binary

/-! Check every static count and lane-selection expression at the
    valid loop indices. Only the index is finite here. The operands
    being rearranged by these shifts remain arbitrary words. -/
namespace ViveProofs.Renderer.Packed
open Vive.Core.IR
open Vive.C.Scalar
open Vive.C.Scalar.Packed (load int position odd spread first offset)
variable {get : Lookup} {i : Nat} {w : LaneWidth}

abbrev Index (get : Lookup) (i : Nat) := Val get (load "i") .u32 i
abbrev half (w : LaneWidth) := size w / 2
abbrev lower (w : LaneWidth) (i : Nat) := i/2 * w.bits
abbrev higher (w : LaneWidth) (i : Nat) := (half w+i/2) * w.bits
abbrev pair (w : LaneWidth) (i : Nat) := 2*(i % half w)*w.bits

theorem limits (hi : i < size w) : lower w i < 64 ∧ higher w i < 64 ∧ pair w i < 64 := by
  cases w <;> simp [lower,higher,pair,size,half,LaneWidth.bits] at * <;> omega

theorem paired (hi : i < size w) : i % half w = if i < half w then i else i - half w := by
  cases w <;> simp [half,size,LaneWidth.bits] at * <;> split <;> omega

private def model (i : Nat) : Lookup := fun _ => some ⟨.u32,some i,true⟩

abbrev Indices (get : Lookup) (w : LaneWidth) (i : Nat) :=
  Val get (position w) .u32 (i*w.bits) ∧ Val get odd .u32 (i%2) ∧
    Val get (spread w 0) .u32 (lower w i) ∧ Val get (spread w (half w)) .u32 (higher w i) ∧
    Test get (first w) (decide (i < half w)) ∧ Val get (offset w) .u32 (pair w i)

private theorem table (w : LaneWidth) : ∀ i : Fin (size w), Indices (model i) w i := by
  cases w <;> decide

private inductive Static : Expr → Prop where
  | index : Static (load "i")
  | constant : Static (int n)
  | binary (l : Static x) (r : Static y) : Static (.binary op x y)

private theorem replay (here : Index get i) (fixed : Static e) : e.eval (model i) = e.eval get := by
  induction fixed with
  | index => exact here.symm
  | constant => rfl
  | binary _ _ l r => simp only [Expr.eval,l,r]

private theorem spread_static (w : LaneWidth) (k : Nat) : Static (spread w k) :=
  .binary (.binary (.binary .index .constant) .constant) .constant

theorem indices (here : Index get i) (hi : i < size w) : Indices get w i := by
  have facts := table w ⟨i,hi⟩
  simp only [Indices,Val,Eval,Test] at facts ⊢
  rw [replay here (show Static (position w) from .binary .index .constant),
      replay here (show Static odd from .binary .index .constant),
      replay here (spread_static w 0), replay here (spread_static w (half w)),
      replay here (show Static (first w) from .binary .index .constant),
      replay here (show Static (offset w) from .binary (.binary .index .constant) .constant)] at facts
  exact facts

end ViveProofs.Renderer.Packed
