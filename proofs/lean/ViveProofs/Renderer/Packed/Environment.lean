-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Packed.Index

/-! Evaluate each C initializer in declaration order. The loop binds
    exactly the input fields needed by its operation. -/
namespace ViveProofs.Renderer.Packed
open Vive.Core.IR
open Vive.C.Scalar
open Header (environment Bindings)
open Vive.C.Scalar.Packed (load inputs ty extract fields Sources declare declarations)
open Arithmetic.Packed (field field_lt)
variable {get : Lookup} {a b i acc : Nat} {w : LaneWidth} {s : Sources} {id : String}

abbrev initial (a b acc i : Nat) := inputs (num a) (num b) (num acc) i
abbrev part (w : LaneWidth) (a i : Nat) := field w.bits a i

structure Raw (get : Lookup) (a b i : Nat) : Prop where
  first : U get (load "a") a
  second : U get (load "b") b
  index : Index get i

structure Frame (get : Lookup) (s : Sources) (w : LaneWidth) (a b i : Nat) : Prop
    extends Raw get a b i where
  x : s ≠ .raw → U get (load "x") (part w a i)
  y : s = .both → U get (load "y") (part w b i)

theorem digit (from_ : U get (load id) a) (idx : Index get i) (ok : i < size w) :
    Val get (extract w id) (ty w) (part w a i) :=
  narrow w (shr from_ (indices idx ok).1 (bound ok).1)

private theorem take (h : Val (environment args) e t n) (fit : n < 2^64) :
    declare args id e = some ((id,num n) :: args) := by
  unfold declare
  rw [h]
  simp [num,converted,exact64 fit]

private def cells (s : Sources) (w : LaneWidth) (a b i : Nat) (values : Bindings) :=
  let left := ("x",num (part w a i)) :: values
  match s with
  | .raw => values
  | .left => left
  | .both => ("y",num (part w b i)) :: left

private theorem init (s : Sources) : Raw (environment (cells s w a b i (initial a b acc i))) a b i := by
  cases s <;> exact ⟨rfl,rfl,rfl⟩

private theorem born : Frame (environment (cells s w a b i (initial a b acc i))) s w a b i := by
  refine ⟨init s,fun left => ?_,fun both => ?_⟩
  · cases s <;> first | contradiction | rfl
  · cases both; rfl

theorem prepared (ok : i < size w) :
    ∃ vars, declarations (fields w s) (initial a b acc i) = some vars ∧
      Frame (environment vars) s w a b i := by
  let vs := initial a b acc i
  let left := cells .left w a b i vs
  let right := cells .both w a b i vs
  have raw : Raw (environment vs) a b i := init (w := w) .raw
  have after : Raw (environment left) a b i := init (w := w) .left
  have l : declare vs "x" (extract w "a") = some left :=
    take (digit raw.first raw.index ok) (big (field_lt ..))
  have r : declare left "y" (extract w "b") = some right :=
    take (digit after.second after.index ok) (big (field_lt ..))
  refine ⟨cells s w a b i vs,?_,born⟩
  change declarations (fields w s) vs = _
  cases s
  · rfl
  · simp [fields,declarations,l,left]
  · simp [fields,declarations,l,r,right]

end ViveProofs.Renderer.Packed
