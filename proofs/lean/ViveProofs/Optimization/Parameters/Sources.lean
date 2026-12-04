-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Parameters.Rename
import Vive.Core.SSA.Joins

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA
variable {valid : Edge → SSA.Value → Prop}

/-- The ordered row collector has the same effect sequence as
reading the predecessors left to right and prepending each result. -/
theorem gather [Monad m] [LawfulMonad m] {keys : List Edge → Prop} (read : (e : Edge) → m {v : SSA.Value // valid e v}) (todo : List Edge)
    (prev : List Row) (order : keys (todo.reverse ++ prev.map Prod.fst)) (ok : Parameter.Describes valid prev) :
    (Subtype.val <$> Parameter.gather read todo prev order ok) =
      todo.foldlM (fun rs edge => do return (edge,(←read edge).val) :: rs) prev := by
  induction todo generalizing prev with
  | nil => simp [Parameter.gather]
  | cons e rest ih => simp [Parameter.gather,List.foldlM_cons,bind_assoc,ih]

theorem rows [Monad m] [LawfulMonad m] (read : (e : Edge) → m {v : SSA.Value // valid e v}) (es : List Edge) :
    (Subtype.val <$> Parameter.rows read es) =
      es.foldlM (fun rs edge => do return (edge,(←read edge).val) :: rs) [] := gather (keys := (· = es.reverse)) _ _ _ _ _

theorem read (fromEdge : (e : Edge) → ST σ {v : SSA.Value // valid e v}) (es : List Edge) :
    (Subtype.val <$> Parameter.rows fromEdge es) =
      es.foldlM (fun rs edge => do return (edge,(←fromEdge edge).val) :: rs) [] := by
  letI : LawfulMonad (ST σ) := inferInstanceAs (LawfulMonad (EStateM Empty σ))
  exact rows _ _

theorem built (given : Parameter.Built p) : Complete p := by
  induction given with
  | fresh => exact covered _
  | renamed _ ih => exact ih.rename _

theorem arity (given : Parameter.Built p) : p.arity = p.edges.length := by
  induction given with
  | fresh key rows =>
    obtain ⟨_,size,keys⟩ := shape key (rows.map Prod.fst) rows.length rows
    simp [size,keys]
  | renamed _ ih => exact ih

end ViveProofs.Optimization.Parameters
