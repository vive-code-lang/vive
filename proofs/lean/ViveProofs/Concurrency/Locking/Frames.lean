-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Calls
import ViveProofs.Concurrency.Blocking.Frames

/-! # Accounting for held locks in the physical worker tree

    Each saved continuation accepts every inferred return of its
    callee, at the held state associated with that return. A
    worker's outermost continuation requires it to leave unheld.
    A parked parent has the same requirement on both children. -/
namespace ViveProofs.Concurrency.Locking
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Machine (Frame Continuation)

variable {p : Checked} {tab : Table}

inductive Stack (tab : Table) : String → Bool → List Continuation → Prop where
  | root (end_ : ∀ tag held, Exit tab name begin tag held → held = false) : Stack tab name begin []
  | push (resume : Resumes tab k.caller.proc.decl.name before k.yes k.no name begin)
      (tail : Stack tab k.caller.proc.decl.name before ks) : Stack tab name begin (k::ks)

def Here (tab : Table) (f : Frame) (ks : List Continuation) (held : Bool) :=
  ∃ input, Stack tab f.proc.decl.name input ks ∧ Site tab f.proc.decl.name input f.pc held

def Parked (tab : Table) (a : Activation) (site : Parallel.Site) :=
  ∃ input, Stack tab a.frame.proc.decl.name input a.stack ∧
    ∀ l r, Site tab a.frame.proc.decl.name input (site.continuation l r) false

inductive Inventory (tab : Table) : Task → Nat → Prop where
  | active (point : Here tab a.frame a.stack held) : Inventory tab (.active a) held.toNat
  | done : Inventory tab (.returned stop grant banks) 0
  | joined (parent : Parked tab a f) (left : Inventory tab l i) (right : Inventory tab r j) :
      Inventory tab (.joining a f cut l r) (i+j)

theorem Worker.frame (start : Worker tab name) (valid : closed p tab) (found : p.findProc? name = some q) :
    Here tab (Machine.frame q args) [] false := by
  have hit := List.find?_some (Checked.findProc?_eq p name ▸ found)
  have eq : q.decl.name = name := eq_of_beq hit
  obtain ⟨init,out⟩ := start.begin valid
  rw [←eq] at init out
  exact ⟨false,.root out,init⟩

def Moved (tab : Table) (held : Bool) : Machine.Next → Prop
  | .next f ks _ => Here tab f ks held
  | .stop .. => held = false

theorem primitive_of_run (run : runOp policy slots mem op = .ok out) : primitive op := by
  unfold primitive
  split <;> first | contradiction | rfl

theorem Here.machine {f : Frame} (here : Here tab f ks held) (valid : closed p tab)
    (found : p.procedure f.proc.decl.name = .ok f.proc)
    (run : Machine.advance p policy f ks m = .ok out) : Moved tab held out := by
  obtain ⟨input,stack,at_⟩ := here
  cases InstructionStep.observed run with
  | fault site => exact (at_.at valid found site).fault
  | jump site => exact ⟨_,stack,(at_.at valid found site).jump⟩
  | ret site =>
    have ret := (at_.at valid found site).ret
    cases stack with
    | root last => exact last _ _ ret
    | push resume tail => exact ⟨_,tail,resume _ _ ret⟩
  | op site raw =>
    exact ⟨_,stack,(at_.at valid found site).advance site (primitive_of_run raw) _⟩
  | refused site _ =>
    obtain ⟨_,_,route⟩ := (at_.at valid found site).calls
    exact ⟨_,stack,route.refused (by simp)⟩
  | call site _ hit reg =>
    rw [←Checked.findProc?_eq] at hit
    obtain ⟨first,return_⟩ := ((at_.at valid found site).called (Blocking.procedure hit)).entered reg
    exact ⟨held,.push return_ stack,first⟩

end ViveProofs.Concurrency.Locking
