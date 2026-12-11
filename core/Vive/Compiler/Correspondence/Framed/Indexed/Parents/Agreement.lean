-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Tree

/-! A positive comparison of two framed operands retains an
    equality proof, including token sites and all call arguments. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed
open Surface (Expr Site Token)

deriving instance DecidableEq for Site, Token

private def atom [DecidableEq α] (a b : α) : Option (PLift (a = b)) :=
  if h : a = b then some ⟨h⟩ else none

mutual
  def agrees : (a b : Expr) → Option (PLift (a = b))
    | .literal a x, .literal b y => do
      let p ← atom a b
      let q ← atom x y
      return ⟨by rw [p.down,q.down]⟩
    | .boolean a x, .boolean b y => do
      let p ← atom a b
      let q ← atom x y
      return ⟨by rw [p.down,q.down]⟩
    | .name a, .name b => do
      let p ← atom a b
      return ⟨by rw [p.down]⟩
    | .unary a x, .unary b y | .propagate a x, .propagate b y => do
      let p ← atom a b
      let q ← agrees x y
      return ⟨by rw [p.down,q.down]⟩
    | .binary a s x, .binary b t y => do
      let p ← atom a b
      let q ← agrees s t
      let r ← agrees x y
      return ⟨by rw [p.down,q.down,r.down]⟩
    | .field x a, .field y b => do
      let p ← atom a b
      let q ← agrees x y
      return ⟨by rw [p.down,q.down]⟩
    | .index s a x, .index t b y => do
      let p ← atom a b
      let q ← agrees s t
      let r ← agrees x y
      return ⟨by rw [p.down,q.down,r.down]⟩
    | .window s a i x, .window t b j y => do
      let p ← atom a b
      let q ← agrees s t
      let h ← agrees i j
      let r ← agrees x y
      return ⟨by rw [p.down,q.down,h.down,r.down]⟩
    | .call a xs, .call b ys => do
      let p ← atom a b
      let q ← agreeArgs xs.toList ys.toList
      return ⟨by have h := q.down; cases xs; cases ys; cases h; rw [p.down]⟩
    | _, _ => none
  termination_by a _ => sizeOf a
  decreasing_by all_goals simp_wf; first | omega | (cases xs; simp; omega)

  private def agreeArgs : (a b : List Expr) → Option (PLift (a = b))
    | [], [] => some ⟨rfl⟩
    | x::xs, y::ys => do
      let p ← agrees x y
      let q ← agreeArgs xs ys
      return ⟨by rw [p.down,q.down]⟩
    | _, _ => none
  termination_by a _ => sizeOf a
end

end Vive.Compiler.Correspondence.Framed.Indexed
