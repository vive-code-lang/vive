-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Dispatch

/-! Identify a counted loop in a scalar helper. It has a zero
    initializer, a literal upper bound and a straight path with
    exactly one increment per iteration. Other writes must use
    distinct variables. -/
namespace Vive.C.Views.Mapping.Fixed
open Scalar (Place Expr)
open Counted (constant operand bump)

inductive Action where
  | jump
  | set (dst : Place) (expr : Expr)
  | increment

def ticks : List Action → Nat
  | [] => 0
  | .increment::xs => ticks xs + 1
  | _::xs => ticks xs

structure Script where
  counter : Place
  limit : UInt64
  body : List Action

inductive Rows (w : Worker) (counter : Place) (pos : Nat) (finish : String) : String → List Action → Prop where
  | done : Rows w counter pos finish finish []
  | jump (row : w.fetch l = some (.jump k)) (tail : Rows w counter pos finish k xs) :
      Rows w counter pos finish l (.jump::xs)
  | set (row : w.fetch l = some (.assign p e k)) (different : scalar? w.vars p ≠ some pos) (tail : Rows w counter pos finish k xs) :
      Rows w counter pos finish l (.set p e::xs)
  | increment (row : w.fetch l = some (.assign counter (bump counter) k)) (tail : Rows w counter pos finish k xs) :
      Rows w counter pos finish l (.increment::xs)

def test (index : Place) (limit : UInt64) := Expr.binary .lt (operand index) (constant limit)

inductive Matches (w : Worker) (origin : String) (t : Script) (exit : String) : Prop where
  | loop (key : word? w.vars t.counter = some pos) (initial : w.fetch origin = some (.assign t.counter (constant 0) header))
      (branch : w.fetch header = some (.branch (test t.counter t.limit) begin_ exit))
      (lap : Rows w t.counter pos header begin_ t.body) (linear : ticks t.body = 1)

private def collect (w : Worker) (counter : Place) (id : Nat) (finish l : String) : Nat → Option {xs // Rows w counter id finish l xs}
  | 0 => none
  | n+1 => do
    if h : l=finish then return ⟨[],h ▸ .done⟩
    match row : w.fetch l with
    | some (.jump k) =>
      let tail ← collect w counter id finish k n
      return ⟨_,.jump row tail.property⟩
    | some (.assign p e k) =>
      let tail ← collect w counter id finish k n
      if separate : scalar? w.vars p ≠ some id then return ⟨_,.set row separate tail.property⟩
      if same : p=counter ∧ e=bump counter then
        return ⟨_,.increment (by rw [same.1,same.2] at row; exact row) tail.property⟩
      none
    | _ => none

def read (w : Worker) (l : String) : Option {v : Script × String // Matches w l v.1 v.2} := do
  let ⟨.assign p init header,start⟩ ← (w.fetch l).attach | none
  let ⟨.branch e body exit,head⟩ ← (w.fetch header).attach | none
  let k ← match e with | .binary .lt _ (.literal _ (.ofNat n)) => some n | _ => none
  let ⟨pos,key⟩ ← (word? w.vars p).attach
  if ok : init = constant 0 ∧ e = test p k.toUInt64 then
    let lap ← collect w p pos header body w.blocks.length
    if one : ticks lap.val = 1 then
      return ⟨(⟨p,k.toUInt64,lap⟩,exit),.loop key (by rwa [ok.1] at start) (by rwa [ok.2] at head) lap.property one⟩
  none

end Vive.C.Views.Mapping.Fixed
