-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Check
import ViveProofs.Concurrency.Communication
import Vive.Compiler.Reference

/-! The service ABI prepares vacant arguments and initial grants, and
    encodes the terminal words, banks, FIFO and transaction receipts
    and publication value. Its fixed stock budget is checked against
    the network’s proved bound. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)

open Waiting.Network (Budget Completion entry_inputs)
open Waiting (Recurrent)
open FrameOccupancy.Composition (Inputs)
open Runnable (grants)

def args (q : CheckedProc) : Slots := Array.replicate q.decl.args.length none
def memory (p : Checked) : Memory := {regions := p.byteData.map ByteArray.mk}

def text (q : CheckedProc) (out : Scheduler.Outcome) (ok : Bool) (slots : Slots) :=
  let rows := (Scheduler.physical slots out.banks).take q.decl.args.length
  Vive.Runtime.Service.observe (grants q) ok ((rows,out.held.1.2),out.held.2) out.protocols

def encode (q : CheckedProc) (out : Scheduler.Outcome) : Result String :=
  match out.stop with
  | .fault message => .error message
  | .returned b slots => .ok (text q out b slots)

def input (p : Checked) (q : CheckedProc) : Input (Result String) :=
  ⟨p,Runnable.boot q (args q) (memory p),encode q⟩

private theorem permits (r : Plan src p name) (typed : Inputs p.records r.scope.proc.decl (args r.scope.proc)) (cfg : RunOptions) :
    Permission ((input p r.scope.proc).source cfg) ∧ Safe ((input p r.scope.proc).source cfg) := by
  constructor <;> rintro _ _ ⟨_,seen⟩
  · exact ⟨_,_,_,_,(Authority.after_schedule r.ready.authority r.ready.member r.ready.fresh (memory p) (args r.scope.proc) 17 seen).1⟩
  · exact Interference.Full.safe (Routing.activeTree (Confluence.visits (scope := r.scope) typed seen))

private theorem raw (c : Communication.Certificate src p name) (b : Budget c.network)
    (typed : Inputs p.records c.scope.proc.decl (args c.scope.proc)) (cfg : RunOptions) :
    ∃ val, Unique (input p c.scope.proc) cfg val := by
  obtain ⟨s,h,k,w,_,_,_,same⟩ := c.converges b (cfg := cfg) (policy := policy cfg) (m := memory p) typed
  exact ⟨encode c.scope.proc (Scheduler.report s h k w), fun ran => by cases same _ _ _ _ _ ran; rfl⟩

private instance : DecidableEq (Result String) := fun a b => by
  cases a <;> cases b <;> simp <;> infer_instance

def check (r : Plan src p name) (b : Budget r.network) (typed : Inputs p.records r.scope.proc.decl (args r.scope.proc)) :
    Result (PLift (∀ cfg, ∃ val, Unique (input p r.scope.proc) cfg val)) :=
  if ok : r.network.states.all (compatible p) then .ok ⟨raw ⟨r,ok⟩ b typed⟩
  else infer (input p r.scope.proc) b.fuel (permits r typed)

def publishes (p : Checked) (q : CheckedProc) (cfg : RunOptions) (ts : List Nat) (report : String) :=
  ∃ s h k w, ((input p q).source cfg).run ts = .ok (.returned s h k,w) ∧ encode q (Scheduler.report s h k w) = .ok report

structure Agreement (p : Checked) (q : CheckedProc) (cfg : RunOptions) (report : String) : Prop where
  public : Vive.Compiler.Service.run p cfg = .ok report
  schedules : Unique (input p.declineAssembly q) cfg (.ok report)
  fair : ∀ turn, Recurrent turn → ∃ n, publishes p.declineAssembly q cfg ((List.range n).map turn) report

theorem agreement (entry : Vive.Compiler.Service.entry p.declineAssembly = .ok (q,g))
    (completion : Completion p.declineAssembly q bound) (enough : bound ≤ 100000)
    (eq : Unique (input p.declineAssembly q) cfg val) : ∃ report, Agreement p q cfg report := by
  obtain ⟨rfl,typed⟩ := entry_inputs entry
  obtain ⟨out,ran,tag,slots,ok,_⟩ := completion.stock cfg (policy cfg) _ (memory p.declineAssembly) 100000 typed enough
  let answer := text q out tag slots
  have pub : Vive.Compiler.Service.run p cfg = .ok answer := by
    dsimp only [policy,memory] at ran
    simp only [Vive.Compiler.Service.run,entry,ran,ok,bind,Except.bind]
    rfl
  have value : val = .ok answer := by
    obtain ⟨_,_,_,_,path,observe⟩ := Schedule.executed_iff.mp ran
    have chosen := eq path
    simp only [input,←observe,encode,ok] at chosen
    exact chosen.symm
  rw [value] at eq
  refine ⟨answer,pub,eq,fun turn recurs => ?_⟩
  obtain ⟨n,_,_,_,_,path,_⟩ := completion.recurrent cfg (policy cfg) _ (memory p.declineAssembly) turn typed recurs
  exact ⟨n,_,_,_,_,path,eq path⟩

end ViveProofs.Concurrency.Communication.Service
