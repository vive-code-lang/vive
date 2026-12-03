-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Packed.VectorParser
import ViveProofs.Renderer.Packed.Loop

/-! Express the value of an individual vector lane. A scalar may be
    broadcast to every lane. A mask selects between two defined arms. -/
namespace ViveProofs.Renderer.Packed.SIMD
open Vive.Core.IR
open Vive.C.Scalar
open Vive.C.Scalar.Packed
open Vive.C.Scalar.Packed.Vector (Atom Context)
variable {w : LaneWidth} {ctx : Context} {get : Lookup} {x y c : Expr} {a b k : Nat} {op : Binary}

abbrev Elem (w : LaneWidth) (ctx : Context) (e : Expr) (n : Nat) := Vector.eval w ctx e = some (.lane n)
abbrev Mask (w : LaneWidth) (ctx : Context) (e : Expr) (b : Bool) := Vector.eval w ctx e = some (.mask b)
abbrev Field (w : LaneWidth) (ctx : Context) (e : Expr) (n : Nat) :=
  (Vector.eval w ctx e).bind (·.digit w) = some n

theorem Elem.field (x : Elem w ctx e a) : Field w ctx e a := by rw [Field,x]; rfl

theorem lhs (xv : Elem w ctx x a) (yv : Field w ctx y b) :
    Vector.eval w ctx (.binary op x y) = Vector.lane w op a b := by
  obtain ⟨t,hit,digit⟩ := Option.bind_eq_some.mp yv
  rw [Vector.eval,xv,hit]
  change (t.digit w).bind (Vector.lane w op a) = _
  rw [digit]
  rfl

theorem rhs (xv : Field w ctx x a) (yv : Elem w ctx y b) :
    Vector.eval w ctx (.binary op x y) = Vector.lane w op a b := by
  obtain ⟨t,hit,digit⟩ := Option.bind_eq_some.mp xv
  rw [Vector.eval,hit,yv]
  cases t <;> simp [Vector.binary,digit,Atom.digit] at * <;> subst a <;> rfl

theorem select (test : Mask w ctx c ok) (yes : Field w ctx x a) (no : Field w ctx y b) :
    Elem w ctx (.cond c x y) (if ok then a else b) := by
  obtain ⟨_,l,x⟩ := Option.bind_eq_some.mp yes
  obtain ⟨_,r,y⟩ := Option.bind_eq_some.mp no
  unfold Elem
  rw [Vector.eval,test]
  simp [l,r,x,y]

theorem zero : Field w ctx (int 0) 0 := by cases w <;> rfl
theorem one : Field w ctx (int 1) 1 := by cases w <;> rfl
theorem limit : Field w ctx (Vector.maximum w) (base w-1) := by cases w <;> rfl

theorem add (l : Elem w ctx x a) (r : Elem w ctx y b) :
    Elem w ctx (.binary .add x y) ((a+b)%base w) := lhs l r.field

theorem sub (l : Field w ctx x a) (r : Elem w ctx y b) :
    Elem w ctx (.binary .sub x y) ((base w+a-b)%base w) := rhs l r

theorem subtract (l : Field w ctx x a) (r : Elem w ctx y b) (fit : Fits w a) (le : b ≤ a) :
    Elem w ctx (.binary .sub x y) (a-b) := by
  have result := sub l r
  rw [Nat.add_sub_assoc le, Nat.add_mod_left, Nat.mod_eq_of_lt (show a-b < base w from Nat.lt_of_le_of_lt (Nat.sub_le ..) fit)] at result
  exact result

theorem mul (l : Elem w ctx x a) (r : Elem w ctx y b) :
    Elem w ctx (.binary .mul x y) (a*b%base w) := lhs l r.field

theorem lt (l : Elem w ctx x a) (r : Elem w ctx y b) :
    Mask w ctx (.binary .lt x y) (a < b) := lhs l r.field

theorem band (l : Elem w ctx x a) (r : Elem w ctx y b) :
    Elem w ctx (.binary .band x y) (a &&& b) := lhs l r.field

theorem bor (l : Elem w ctx x a) (r : Elem w ctx y b) :
    Elem w ctx (.binary .bor x y) (a ||| b) := lhs l r.field

theorem xor (l : Elem w ctx x a) (r : Elem w ctx y b) :
    Elem w ctx (.binary .xor x y) (a ^^^ b) := lhs l r.field

theorem shr (l : Elem w ctx x a) (r : Field w ctx y k) (ok : k < w.bits) :
    Elem w ctx (.binary .shr x y) (a / 2^k) := by rw [Elem,lhs l r]; simp [Vector.lane,ok]

theorem shl (l : Elem w ctx x a) (r : Field w ctx y k) (ok : k < w.bits) :
    Elem w ctx (.binary .shl x y) (a * 2^k % base w) := by rw [Elem,lhs l r]; simp [Vector.lane,ok]

/-- Scalar operators inside the vector expression, prior to broadcast. -/
inductive ScalarExpr (ctx : Context) (get : Lookup) : Expr → Prop where
  | literal : ScalarExpr ctx get (.literal t n)
  | name (same : ctx key = ((load key).eval get).map Atom.scalar) : ScalarExpr ctx get (load key)
  | binary {op : Binary} {a b : Expr} (x : ScalarExpr ctx get a) (y : ScalarExpr ctx get b) : ScalarExpr ctx get (.binary op a b)
  | cast {a : Expr} (x : ScalarExpr ctx get a) : ScalarExpr ctx get (.cast t a)

theorem scalar_eq (fixed : ScalarExpr ctx get x) : Vector.eval w ctx x = (x.eval get).map Atom.scalar := by
  induction fixed with
  | name same => exact same
  | literal =>
    simp only [Expr.eval,Vector.eval]
    split <;> rfl
  | @cast t x _ ih =>
    rw [Vector.eval,Expr.eval,ih]
    cases x.eval get <;> rfl
  | @binary op a b _ _ l r =>
    rw [Vector.eval,Expr.eval,l,r]
    cases a.eval get <;> cases b.eval get <;> rfl

theorem broadcast (h : ScalarExpr ctx get e) (value : Val get e t a) (fit : Fits w a) : Field w ctx e a := by
  rw [Field,scalar_eq h,value]
  change some ((ty w).pattern a) = some a
  have key : (ty w).pattern a = ((ty w).convert a).toNat := by cases w <;> rfl
  rw [key,truncate,Nat.mod_eq_of_lt fit]
  rfl

end ViveProofs.Renderer.Packed.SIMD
