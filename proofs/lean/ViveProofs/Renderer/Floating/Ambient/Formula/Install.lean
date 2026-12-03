-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Formula.Match
import ViveProofs.Arithmetic.Ambient.Formula.Frame
import ViveProofs.Renderer.Floating.Ambient.Storage

/-!
# Ordered publication through a row of distinct result pointers

The call frame supplies an allocated writable object at each output
position. For a well-typed result row the sequence of assignments
is defined. Each output position holds its own new value; all other
physical objects keep their original contents.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Formula

open Vive.IEEE.Ambient
open Vive.IEEE.Ambient.Formula (Program)
open Vive.C.Scalar (Store put)
open Vive.C.Floating.Ambient (object storage publish capture)
open Vive.C.Floating.Ambient.Formula (writeAll publishAll)
open Arithmetic.Ambient.Formula (output_fit)
open Vive.Core.Reference.Ambient.Formula (frame)
open Vive.Core.Reference (Slots)

def Writable (s : Store) (i : Nat) (ps : List Port) :=
  ∀ (j : Nat) p, ps[j]? = some p → ∃ bits, s (i+j) = some ⟨storage p,bits,true⟩

structure Ready (p : Program) (args : Slots) (s : Store) (xs : List UInt64) : Prop where
  valid : Supplied p.inputs xs
  logical : args = frame p xs none
  physical : capture s 0 p.inputs = some xs
  writable : Writable s p.inputs.length p.outputs

theorem ready {p : Program} (valid : Supplied p.inputs xs) (stored : Incoming s 0 p.inputs xs)
    (out : Writable s p.inputs.length p.outputs) : Ready p (frame p xs none) s xs :=
  ⟨valid,rfl,capture_eq valid stored,out⟩

def install (s : Store) (i : Nat) : List Port → List UInt64 → Store
  | p::ps,x::xs => install (put s i (object p x)) (i+1) ps xs
  | _,_ => s

def updated (s : Store) (p : Program) : Option (List UInt64) → Store
  | none => s
  | some xs => install s p.inputs.length p.outputs xs

theorem install_other (other : j < i ∨ i+ps.length ≤ j) : install s i ps xs j = s j := by
  induction ps generalizing xs i s with
  | nil => rfl
  | cons p ps ih =>
    cases xs with
    | nil => rfl
    | cons =>
      simp only [List.length_cons] at other
      rw [install,ih (by omega),put,if_neg (by omega)]

theorem install_at {k : Nat} (port : ps[k]? = some p) (value : xs[k]? = some x) :
    install s i ps xs (i+k) = some (object p x) := by
  induction ps generalizing s i k xs with
  | nil => simp at port
  | cons p' ps ih =>
    cases xs with
    | nil => simp at value
    | cons x' xs =>
      cases k with
      | zero =>
        cases Option.some.inj port
        cases Option.some.inj value
        rw [Nat.add_zero, install, install_other (by omega), put, if_pos rfl]
      | succ k =>
        rw [install, show i+(k+1) = (i+1)+k by omega]
        exact ih port value

private theorem tail (w : Writable s i (p::ps)) : Writable (put s i obj) (i+1) ps := by
  intro n t slot
  rw [put,if_neg (show i ≠ i+1+n by omega),show i+1+n = i+(n+1) by omega]
  exact w (n+1) t slot

theorem write_all (w : Writable s i ps) (fit : Supplied ps xs) :
    writeAll s i ps xs = some (install s i ps xs) := by
  induction ps generalizing xs s i with
  | nil => cases xs <;> first | rfl | contradiction
  | cons p ps ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨_,cell⟩ := w 0 p rfl
      rw [Nat.add_zero] at cell
      have h := ih (tail (obj := object p x) w) fit.2
      simp [writeAll, publish, cell, fit.1, guard, install, h]

theorem published (ready : Ready p args s xs) (exec : Program.Exec p host xs start out stop) :
    publishAll s p out = some (updated s p out) := by
  cases out with
  | none => rfl
  | some values => exact write_all ready.writable (output_fit exec)

end ViveProofs.Renderer.Floating.Ambient.Formula
