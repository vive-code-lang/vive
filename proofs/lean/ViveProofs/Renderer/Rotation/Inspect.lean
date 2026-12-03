-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Capture

/-! Check the parsed instruction against the native emitter's slot
    map and Core selector. The physical input reads are independent
    of the immutable temporaries declared by the prefix. -/
namespace ViveProofs.Renderer.Rotation
open Vive.Core Native
open MaskedRotate (Run)
open Vive.C.Scalar (Store Address Expr State)
open Renderer.Workers (WordVal)
open Renderer.Statement (plain)
open ScalarC (Homes homes)
variable {h : Homes} {e : Emitter} {slots : Reference.Slots} {addr : Address} {store : Store}
variable {run : Run} {first yes : Nat} {op : Bin} {x n : Arg} {src : String}

def dest (h : Homes) (i : Nat) : Option Dest :=
  (h.place i).map fun p => ⟨p,h.widen i⟩

def targets (h : Homes) (first : Nat) (run : Run) : Option Dests := do
  return ⟨← dest h first,← dest h run.complement,← dest h run.second,← dest h run.merged,← dest h run.result⟩

structure CapturedSite (e : Emitter) (op : Bin) (first : Nat) (x n : Arg) (yes : Nat) (src : String) where
  run : Run
  ps : Dests
  base : Expr
  dist : Expr
  selector : MaskedRotate.afterShift? e.proc op first x n yes = some run
  dests : targets (homes e) first run = some ps
  fromX : (homes e).arg x = some base
  fromN : (homes e).arg n = some dist
  read : Captured run ps (base,dist) yes src

def inspect (e : Emitter) (op : Bin) (first : Nat) (x n : Arg) (yes : Nat) (src : String) :
    Option (CapturedSite e op first x n yes src) :=
  match r : MaskedRotate.afterShift? e.proc op first x n yes with
  | none => none
  | some run =>
    match ps : targets (homes e) first run, a : (homes e).arg x, b : (homes e).arg n with
    | some d, some u, some v =>
      if ok : Captured run d (u,v) yes src then some ⟨run,d,u,v,r,ps,a,b,ok⟩ else none
    | _,_,_ => none

theorem param (input : h.arg x = some v) (read : WordVal ((State.enter [] store).lookup addr) v a) :
    Setup.Param store addr v a := by
  intro vars
  cases x with
  | lit => cases input; exact read
  | reg i =>
    unfold Homes.arg at input
    obtain ⟨p,_,last_⟩ := Option.bind_eq_some.mp input
    cases eq : h.widen i <;> simp [eq] at last_ <;> subst v <;> exact read

end ViveProofs.Renderer.Rotation
