-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Formula
import ViveProofs.Renderer.Words.Algebra

/-! Hoisting a word calculation is safe when every dependency is
    initialized. This also applies when a branch might have skipped
    the original evaluation on this lap. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Words (number)
variable {a : Address} {s : Store} {x y : Expr}

def cell (v : UInt64) : Cell := ⟨.u64,some v.toNat,true⟩
abbrev Set (a : Address) (s : Store) (p : Place) := ∃ v, s (a p) = some (cell v)
abbrev Full (a : Address) (s : Store) (xs : List Place) := ∀ p ∈ xs, Set a s p
abbrev get (a : Address) (s : Store) := (State.enter [] s).lookup a

theorem load (hit : s (a p) = some (cell v)) :
    (Expr.load (.outer p)).eval (get a s) ops = some (number v) := by
  rw [Expr.eval]
  change (s (a p)).bind _ = _
  rw [hit]
  rfl

private theorem binary (ordinary : Ordinary op) (v w : UInt64) :
    ∃ u, Vive.C.Scalar.binary op (number v) (number w) = some (number u) := by
  simp only [Ordinary,List.mem_cons,List.not_mem_nil,or_false] at ordinary
  rcases ordinary with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,Words.add v w⟩
  · exact ⟨_,Words.sub v w⟩
  · exact ⟨_,Words.mul v w⟩
  · exact ⟨_,Words.band v w⟩
  · exact ⟨_,Words.bor v w⟩
  · exact ⟨_,Words.xor v w⟩

private theorem shift (moves : Shift op) (v w : UInt64) :
    ∃ u, Vive.C.Scalar.binary op (number v) (number (w % 64)) = some (number u) := by
  rcases moves with rfl | rfl
  · exact ⟨_,Words.shl v w⟩
  · exact ⟨_,Words.shr v w⟩

private theorem parts (ok : Full a s (sources (.binary op x y))) :
    Full a s (sources x) ∧ Full a s (sources y) := by
  simp only [sources,Scoped.references,List.filterMap_append,Full,List.forall_mem_append] at ok
  exact ok

theorem total (proof : Formula x) (ok : Full a s (sources x)) :
    ∃ v, x.eval (get a s) ops = some (number v) := by
  induction proof with
  | input p =>
    obtain ⟨v,hit⟩ := ok p List.mem_cons_self
    exact ⟨v,load hit⟩
  | literal n fit =>
    refine ⟨Vive.Core.intWord n,?_⟩
    rw [Expr.eval,if_pos (show 0 ≤ n ∧ n ≤ CType.u64.upper from fit),number,Workers.decoded n fit]
  | binary prim _ _ l r =>
    obtain ⟨v,hv⟩ := l (parts ok).1
    obtain ⟨w,hw⟩ := r (parts ok).2
    rw [Expr.eval,hv,hw]
    exact binary prim v w
  | shift moves _ _ l r =>
    obtain ⟨v,hv⟩ := l (parts ok).1
    obtain ⟨w,hw⟩ := r (parts (parts ok).2).1
    rw [Expr.eval,hv,Expr.eval,hw]
    rw [show (Expr.literal .int 63).eval (get a s) ops = some ⟨.int,63⟩ from rfl]
    change ∃ z, (Vive.C.Scalar.binary .band (number w) ⟨.int,63⟩).bind (Vive.C.Scalar.binary _ (number v)) = some (number z)
    rw [Words.mask]
    exact shift moves v w

end ViveProofs.Renderer.Motion
