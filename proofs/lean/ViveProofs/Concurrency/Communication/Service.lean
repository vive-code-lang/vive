-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Stock
import Vive.Compiler.Inspect

/-! # Service results under arbitrary worker orders

    From the exact linked main, derive a productive control budget
    and agreement of observable outcomes. This covers every service
    configuration, including a denied bank epoch. A recurrent order
    eventually publishes the stock result. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)

open Waiting.Network (entry_inputs)
open Runnable (grants)

structure Certificate (p : Checked) where
  graph : Checked
  reached : p.reachable "main" = .ok graph
  root : CheckedProc
  entry : Vive.Compiler.Service.entry graph.declineAssembly = .ok (root,grants root)
  results : ∀ cfg, ∃ report, Agreement graph root cfg report

def certify (p : Checked) : Result (Certificate p) :=
  match reached : p.reachable "main" with
  | .error why => .error why
  | .ok graph =>
    let g := graph.declineAssembly
    match entry : Vive.Compiler.Service.entry g with
    | .error why => .error why
    | .ok (q,_) => do
      let r ← Communication.plan (Vive.Compiler.Inspect.declarations g) g "main"
      let some b := r.network.budget? | throw "unable to bound the service control graph"
      if enough : b.fuel ≤ 100000 then
        have root : q = r.scope.proc := Option.some.inj ((Authority.entry_spec entry).root.symm.trans r.scope.resolved)
        have ready : Vive.Compiler.Service.entry g = .ok (r.scope.proc,grants r.scope.proc) := by
          rw [entry,(entry_inputs entry).1,root]
        let checked ← check r b (entry_inputs ready).2
        return ⟨graph,reached,_,ready,fun cfg => by
          obtain ⟨_,ok⟩ := checked.down cfg
          exact agreement ready (b.complete r.ready r.closed) enough ok⟩
      throw "the network bound exceeds the stock service budget"

theorem Certificate.reference (c : Certificate p) (read : RunOptions.parse {} flags = .ok cfg) :
    ∃ report, Vive.Compiler.reference p ("--observe"::flags) = .ok report ∧ Agreement c.graph c.root cfg report := by
  obtain ⟨report,ok⟩ := c.results cfg
  refine ⟨report,?_,ok⟩
  have no : "--observe" ≠ "main" := by decide
  simp [Vive.Compiler.reference,no,read,c.reached,ok.public,bind,Except.bind,pure,Except.pure]

def Verified (files : Vive.Source.Files) := ∃ p, Vive.Compiler.fromFiles files = .ok p ∧ Nonempty (Certificate p)

def certifyFiles (files : Vive.Source.Files) : Result (PLift (Verified files)) :=
  match compiled : Vive.Compiler.fromFiles files with
  | .error why => .error why
  | .ok p => do
    let ready ← certify p
    return ⟨p,compiled,⟨ready⟩⟩

/-- Execute the real service model under a specified worker order. -/
def observe (p : Checked) (q : CheckedProc) (cfg : RunOptions) (ts : List Nat) :
    Result {r // publishes p q cfg ts r} :=
  match run : ((input p q).source cfg).run ts with
  | .error why => .error why
  | .ok (.returned s h b,w) =>
    match rendered : encode q (Scheduler.report s h b w) with
    | .error why => .error why
    | .ok r => .ok ⟨r,s,h,b,w,run,rendered⟩
  | _ => .error "the worker schedule is still live"

theorem Agreement.publishes (ok : Agreement p q cfg report) (actual : publishes p.declineAssembly q cfg ts r) : r = report := by
  obtain ⟨_,_,_,_,run,answer⟩ := actual
  exact Except.ok.inj (answer.symm.trans (ok.schedules run))

/-- Two concrete orders that distinguish observable service results. -/
structure Conflict (p : Checked) (cfg : RunOptions) (xs ys : List Nat) where
  graph : Checked
  reached : p.reachable "main" = .ok graph
  root : CheckedProc
  entry : Vive.Compiler.Service.entry graph.declineAssembly = .ok (root,grants root)
  first : {r // publishes graph.declineAssembly root cfg xs r}
  second : {r // publishes graph.declineAssembly root cfg ys r}
  differs : first.val ≠ second.val

def conflict (p : Checked) (cfg : RunOptions) (xs ys : List Nat) : Result (Conflict p cfg xs ys) :=
  match reached : p.reachable "main" with
  | .error why => .error why
  | .ok graph =>
    match entry : Vive.Compiler.Service.entry graph.declineAssembly with
    | .error why => .error why
    | .ok (q,_) => do
      let l ← observe graph.declineAssembly q cfg xs
      let r ← observe graph.declineAssembly q cfg ys
      if neq : l.val ≠ r.val then
        return ⟨graph,reached,q,by rw [entry,(entry_inputs entry).1],l,r,neq⟩
      throw "both schedules publish the same result"

theorem Conflict.excludes (x : Conflict p cfg xs ys) : ¬Nonempty (Certificate p) := by
  rintro ⟨⟨graph,reached,q,entry,results⟩⟩
  cases Except.ok.inj (x.reached.symm.trans reached)
  cases congrArg Prod.fst (Except.ok.inj (x.entry.symm.trans entry))
  obtain ⟨report,ok⟩ := results cfg
  exact x.differs ((ok.publishes x.first.property).trans (ok.publishes x.second.property).symm)

end ViveProofs.Concurrency.Communication.Service
