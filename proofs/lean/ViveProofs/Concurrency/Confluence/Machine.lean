-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Primitive
import Vive.Core.Reference.InstructionStep
import Vive.Core.Reference.Scheduler.FrameStep

namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference
open Machine (Next)
open Scheduler (Activation)

def basic : Instr → Bool
  | .jump .. | .ret .. | .step (.call ..) .. => true
  | .step op .. => primitive op
  | .fault => false

def body : Next → Job
  | .stop result_ _ => .done result_
  | .next frame stack _ => .live ⟨frame,stack⟩

def memory : Next → Memory
  | .stop _ m | .next _ _ m => m

def replace (m : Memory) : Next → Next
  | .stop s _ => .stop s m
  | .next f ks _ => .next f ks m

private theorem body_replace (v : Next) : body (replace m v) = body v := by cases v <;> rfl
private theorem memory_replace (v : Next) : memory (replace m v) = m := by cases v <;> rfl

theorem lifted {f : Machine.Frame} (ok : f.proc.code[f.pc]?.any basic)
    (move : Machine.advance p policy f stack m = .ok u) (other : Memory) :
    Machine.advance p policy f stack other = .ok (replace (apply other (Thread.write ⟨f,stack⟩)) u) := by
  cases InstructionStep.observed move with
  | fault site => simp [site,basic] at ok
  | jump site => simp [Machine.advance,site,Thread.write,replace,apply,bind,pure,Except.pure]
  | ret site => cases stack <;> simp [Machine.advance,site,Thread.write,replace,apply,bind,pure,Except.pure]
  | refused site refuse =>
    simp [Machine.advance,site,Thread.write,replace,record,apply,refuse,bind,Except.bind,pure,Except.pure]
  | call site args found plain =>
    simp [Machine.advance,site,Thread.write,replace,record,apply,args,Machine.findProc,Checked.findProc?_eq,
      found,plain,bind,Except.bind,pure,Except.pure,Machine.frame]
  | @op op y n out site raw =>
    have yes : primitive op := by
      simp only [site,Option.any_some] at ok
      cases op <;> first | exact ok | contradiction
    have done := Machine.advance_of_runOp (p := p) (stack := stack) site (transport yes raw other)
    simpa only [Thread.write,site,bind,Option.bind,replace] using done

theorem machine (ok : f.proc.code[f.pc]?.any basic)
    (move : Machine.advance p policy f stack m = .ok u) (other : Memory) :
    (Machine.advance p policy f stack other).map body = .ok (body u) ∧
      memory u = apply m (Thread.write ⟨f,stack⟩) := by
  rw [lifted ok move other,Except.map,body_replace]
  have same := Except.ok.inj (move.symm.trans (lifted ok move m))
  exact ⟨rfl,(congrArg memory same).trans (memory_replace u)⟩

theorem replayed (ok : f.proc.code[f.pc]?.any basic)
    (move : Machine.advance p policy f stack m = .ok u) (other : Memory) :
    (Machine.advance p policy f stack other).map (fun v => (body v,memory v)) =
      .ok (body u,apply other (Thread.write ⟨f,stack⟩)) := by
  rw [lifted ok move other,Except.map,body_replace,memory_replace]

def Permit (cfg : Vive.Runtime.Service.RunOptions) (a : Activation) :=
  ∀ i n fresh, Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = some (i,n,fresh) →
    Scheduler.allocationDenied cfg a i fresh = false

theorem Permit.none (h : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = none) : Permit cfg a := by
  intro _ _ _ hit
  rw [h] at hit
  cases hit

theorem permitted {a : Activation} (allow : Permit cfg a)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) :
    ∃ u, Machine.advance p policy a.frame a.stack w.memory = .ok u ∧ body u = job t ∧ memory u = v.memory := by
  cases v
  cases Scheduler.frame_step ran with
  | denied get blocked => rw [allow _ _ _ get] at blocked; cases blocked
  | stop move => exact ⟨_,move,rfl,rfl⟩
  | next move => exact ⟨_,move,rfl,rfl⟩

/-- The call/return path also moves grant and bank records. Project
    only the resulting frame, continuation stack and byte store. -/
theorem framed {a : Activation} (none_ : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = none)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) :
    ∃ u, Machine.advance p policy a.frame a.stack w.memory = .ok u ∧ body u = job t ∧ memory u = v.memory :=
  permitted (Permit.none none_) ran

end ViveProofs.Concurrency.Confluence
