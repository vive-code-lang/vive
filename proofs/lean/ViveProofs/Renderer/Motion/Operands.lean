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

theorem parts (ok : Full a s (sources (.binary op x y))) :
    Full a s (sources x) ∧ Full a s (sources y) := by
  simp only [sources,Scoped.references,List.filterMap_append,Full,List.forall_mem_append] at ok
  exact ok

theorem shift_parts (ok : Full a s (sources (SignedShift.word w x y))) :
    Full a s (sources x) ∧ Full a s (sources y) := by
  simp only [sources,SignedShift.word,SignedShift.call,SignedShift.count,Scoped.references,List.append_nil,
    List.filterMap_append,Full,List.forall_mem_append] at ok
  exact ok

theorem arms (ok : Full a s (sources (.cond t x y))) :
    Full a s (sources t) ∧ Full a s (sources x) ∧ Full a s (sources y) := by
  simp only [sources,Scoped.references,List.filterMap_append,Full,List.forall_mem_append,List.append_assoc] at ok
  exact ok

private theorem typeOf (op : Binary) (h : Ordinary op) : op.type .u64 .u64 = .u64 := by
  simp only [Ordinary,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem kind (proof : Formula x) (ok : Full a s (sources x)) : x.type (get a s) = some .u64 := by
  induction proof with
  | input p =>
    obtain ⟨v,hit⟩ := ok p List.mem_cons_self
    change (s (a p)).map _ = _
    simp [hit,cell]
  | literal | signed => rfl
  | binary prim _ _ l r =>
    rw [Expr.type,l (parts ok).1,r (parts ok).2]
    exact congrArg some (typeOf _ prim)
  | shift moves _ _ l r =>
    rw [Expr.type,l (parts ok).1,Expr.type,r (parts (parts ok).2).1]
    rcases moves with rfl | rfl <;> rfl
  | choose _ _ _ _ _ _ _ l r =>
    rw [Expr.type,l (arms ok).2.1,r (arms ok).2.2]
    rfl

end ViveProofs.Renderer.Motion
