-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Inspect

/-! A retained specialization takes five actual Core transitions. Its
    ordinary path takes one. This includes a function with output
    slots aliased to legal intermediate positions. -/
namespace ViveProofs.Renderer.Rotation
open Vive.Core Native Reference Reference.Machine
open MaskedRotate (Run)
open Vive.C.Scalar (Store Address State)
open Renderer.Workers (WordVal)
open Renderer.Statement (plain)
open Renderer.Groups (Steps)
variable {e : Emitter} {addr : Address} {store : Store} {lhs rhs : UInt64}
variable {pc first yes no : Nat} {op : Bin} {x n : Arg} {src : String}

def count (fast : Bool) := if fast then 5 else 1

def frame (q : CheckedProc) (first yes : Nat) (slots : Slots) (run : Run) (v : Values) (fast : Bool) : Frame :=
  if fast then ⟨q,run.finish,update slots first run v⟩
  else ⟨q,yes,Product.write slots first v.first⟩

theorem CapturedSite.steps (c : CapturedSite e op first x n yes src) (hit : site e.proc pc op first x n yes)
    (x_ : readArg slots x = .ok lhs) (n_ : readArg slots n = .ok rhs) (room : Space c.run first slots.size)
    (hx : WordVal ((State.enter [] store).lookup addr) c.base lhs)
    (hn : WordVal ((State.enter [] store).lookup addr) c.dist rhs)
    (can : c.ps.ready addr store) (sep : c.ps.apart addr) :
    let v := values c.run lhs rhs
    let fast := chosen c.run profile lhs rhs known
    Steps graph policy (.next ⟨e.proc,pc,slots⟩ stack m) (count fast)
      (.next (frame e.proc first yes slots c.run v fast) stack m) ∧
    exec c.run.width c.run.leftFirst profile src addr store known = some (outcome c.run c.ps yes store addr v fast) := by
  obtain ⟨_,_,_,shape⟩ := selected c.selector
  refine ⟨?_,c.read.effect shape.small can sep (param c.fromX hx) (param c.fromN hn)⟩
  cases chosen c.run profile lhs rhs known
  · have direction : site e.proc pc (shift c.run.leftFirst) first x n yes := by rw [←shape.direction]; exact hit
    exact .step (first_step direction x_ n_) .refl
  · exact shape.steps hit room x_ n_

structure Issued (e : Emitter) (uses : Vive.C.Statement.Targets) (pc : Nat) where
  op : Bin
  dst : Nat
  x : Arg
  n : Arg
  yes : Nat
  no : Nat
  stmt : Vive.C.Statement
  found : e.proc.code[pc]? = some (.step (.bin op dst x n) yes no)
  emitted : Instructions.emitOp e [] pc (.bin op dst x n) yes no .ordinary = .ok stmt
  captured : CapturedSite e op dst x n yes (plain uses stmt)

def read (e : Emitter) (uses : Vive.C.Statement.Targets) (pc : Nat) : Option (Issued e uses pc) :=
  match at_ : e.proc.code[pc]? with
  | some (.step (.bin op dst x n) yes no) =>
    match ran : Instructions.emitOp e [] pc (.bin op dst x n) yes no .ordinary with
    | .ok stmt => (inspect e op dst x n yes (plain uses stmt)).map (⟨op,dst,x,n,yes,no,stmt,at_,ran,·⟩)
    | _ => none
  | _ => none

end ViveProofs.Renderer.Rotation
