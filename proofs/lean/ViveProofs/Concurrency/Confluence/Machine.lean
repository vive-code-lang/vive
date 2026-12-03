-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Primitive
import Vive.Core.Reference.InstructionStep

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

private theorem useOp (site : f.proc.code[f.pc]? = some (.step op y n)) (admit : primitive op)
    (raw : runOp policy f.slots m op = .ok val) :
    Machine.advance p policy f stack m =
      .ok (.next {f with slots := val.slots,pc := if val.ok then y else n} stack val.mem) := by
  simp [Machine.advance,site,bind,Except.bind,pure,Except.pure]
  split <;> simp_all [primitive,plain]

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
      simp only [site,Option.any_some,basic] at ok
      cases op <;> first | exact ok | contradiction
    have done := useOp (p := p) (stack := stack) site yes (transport yes raw other)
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

/-- The call/return path also moves grant and bank records. Project
    only the resulting frame, continuation stack and byte store. -/
theorem framed {a : Activation} (none_ : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = none)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) :
    ∃ u, Machine.advance p policy a.frame a.stack w.memory = .ok u ∧ body u = job t ∧ memory u = v.memory := by
  unfold Scheduler.advanceFrame at ran
  dsimp only at ran
  simp only [none_] at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨u,move,done⟩ := Result.bind_ok ran
  refine ⟨u,move,?_⟩
  cases u with
  | stop => cases done; exact ⟨rfl,rfl⟩
  | next f ks m =>
    dsimp only at done
    repeat' first
      | (cases done; exact ⟨rfl,rfl⟩)
      | contradiction
      | split at done
      | (obtain ⟨_,_,done⟩ := Result.bind_ok done)

private instance : Inhabited Vive.System.Row := ⟨Vive.System.Row.empty 0⟩

def Permit (cfg : Vive.Runtime.Service.RunOptions) (a : Activation) :=
  ∀ i n fresh, Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = some (i,n,fresh) →
    (!cfg.allocation || cfg.deny == some (a.banks[i]!.bank,a.banks[i]!.next) || (fresh && a.banks[i]!.next ≥ 2^64-1)) = false

theorem Permit.none (h : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = none) : Permit cfg a := by
  intro _ _ _ hit
  rw [h] at hit
  cases hit

private inductive Issuer : Instr → Prop where
  | allocate : Issuer (.step (.alloc i src) y n)
  | words : Issuer (.step (.fromWords i src) y n)
  | reserve : Issuer (.step (.reserve i src) y n)

private theorem kind (h : Scheduler.allocation? d ins = some value) : Issuer ins := by
  unfold Scheduler.allocation? at h
  split at h <;> first | contradiction | constructor

theorem permitted {a : Activation} (allow : Permit cfg a)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) :
    ∃ u, Machine.advance p policy a.frame a.stack w.memory = .ok u ∧ body u = job t ∧ memory u = v.memory := by
  cases alloc : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]!
  · exact framed alloc ran
  rename_i info
  obtain ⟨i,n,fresh⟩ := info
  unfold Scheduler.advanceFrame at ran
  dsimp only at ran
  simp only [alloc,allow i n fresh alloc,Bool.false_eq_true,if_false] at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨u,move,done⟩ := Result.bind_ok ran
  refine ⟨u,move,?_⟩
  cases u with
  | stop => cases done; exact ⟨rfl,rfl⟩
  | next f ks m =>
    have shape := kind alloc
    generalize site : a.frame.proc.code[a.frame.pc]! = ins at shape done
    cases shape <;> dsimp only at done
    all_goals
      repeat' first
        | (cases done; exact ⟨rfl,rfl⟩)
        | split at done
        | (obtain ⟨_,_,done⟩ := Result.bind_ok done)

end ViveProofs.Concurrency.Confluence
