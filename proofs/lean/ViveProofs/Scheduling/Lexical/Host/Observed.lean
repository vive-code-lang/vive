-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Domains
import ViveProofs.Scheduling.Lexical.Host.Report
import ViveProofs.HostEntry.Separation

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open ViveProofs.Scheduling.Admission (Origin)
open Vive.Compiler.Correspondence.Lexical
open ViveProofs.HostEntry (Invocation)

abbrev Presentation := Option Packet → Memory → RunReport × Array ByteArray

/-- Execute the source with ordinary host inputs. The presentation
    defines the published result, and the literal pool precedes
    the external byte regions. All computation uses the lexical
    evaluator and the selected launch policy. -/
def present (finish : Presentation) (program : Result Borrowed.Program) (name : String) (data : Array (Array UInt8))
    (inputs : List HostInput) (n : Nat) (policy : RunPolicy) : Option (RunReport × Array ByteArray) := do
  let p ← program.toOption
  let d ← p.find name
  let (args,mem) ← start data d.decl.params inputs
  let (_,v,final) ← (p.serial policy).evaluate n name args mem
  return finish v final

def evaluate (program : Result Borrowed.Program) (name : String) (header : Proc) (data : Array (Array UInt8)) :=
  present (report header data.size) program name data

private theorem computed {p : Borrowed.Program} (lookup : p.find name = some d) :
    (∃ n, present finish (.ok p) name data xs n policy = some out) ↔
      ∃ args mem v final, start data d.decl.params xs = some (args,mem) ∧
        (p.serial policy).produces name args mem v final ∧ out = finish v final := by
  simp only [present,Except.toOption,bind,Option.some_bind,lookup]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨⟨args,mem⟩,supply,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨log,v,fin⟩,answer,eq⟩ := Option.bind_eq_some.mp h
    exact ⟨args,mem,v,fin,supply,Borrowed.Program.evaluate_iff.mpr ⟨n,log,answer⟩,(Option.some.inj eq).symm⟩
  · rintro ⟨args,mem,v,fin,supply,answer,rfl⟩
    obtain ⟨n,log,h⟩ := Borrowed.Program.evaluate_iff.mp answer
    exact ⟨n,by simp [supply,h]⟩

variable {α : Type} [Origin α] {src : Result α} (c : Certificate src compiled name target nominal layout)

def Publishes (finish : Presentation) :=
  ∀ {v slots m r bs}, layout.exposed c.lexical.entry.profile.arity (layout.width c.lexical.entry.profile.result) v slots →
    (ViveProofs.HostEntry.Reported c.graph c.lexical.entry.proc.decl (.returned (layout.flag v) slots) m r bs ↔
      (r,bs) = finish v m)

private theorem invocation (abi : Publishes c finish) (valid : nominal → accepted (src.map Origin.program) name xs) :
    (∃ n, Invocation c.graph c.lexical.entry.proc xs n policy r bs) ↔
      ∃ args mem v final, start c.graph.byteData c.lexical.entry.defn.decl.params xs = some (args,mem) ∧
        ((Origin.program c.original).serial policy).produces name args mem v final ∧
        (r,bs) = finish v final := by
  let proof := c.lexical.entry.valid
  constructor
  · rintro ⟨n,slots,mem,out,final,h,run,obs⟩
    obtain ⟨args,ready,rfl⟩ := (initial_iff proof).mp h
    obtain ⟨v,slots,produces,rfl,out⟩ := backward c.lexical c.route (domains c valid ready) h.exclusive (start_aligned proof ready) run
    exact ⟨_,_,_,_,ready,produces,(abi out).mp obs⟩
  · rintro ⟨args,mem,v,final,ready,produces,obs⟩
    have h := (initial_iff (g := c.graph) proof).mpr ⟨args,ready,rfl⟩
    obtain ⟨fits,n,slots,run,out,_⟩ :=
      (invokedRoot_iff c.lexical c.route (domains c valid ready) c.prepared.capabilities h.exclusive).mp produces
    obtain ⟨⟨_,_⟩,given⟩ := Option.isSome_iff_exists.mp (proof.carriers.aligned.mpr fits)
    rw [(Vive.Compiler.Correspondence.Lexical.Borrowed.Formals.given given).count,proof.abi.width] at out
    exact ⟨n,_,mem,_,final,h,run,(abi out).mpr obs⟩

/-- Every host report, including its output names, all counters
    and the external bytes on refusal, has an independent source
    evaluation. Every source report occurs at a finite host fuel. -/
theorem publishes (abi : Publishes c finish) (valid : nominal → accepted (src.map Origin.program) name xs) :
    (∃ n, (compiled >>= fun graph => runHostObserved graph target xs n policy) = .ok out) ↔
      (∃ n, present finish (src.map Origin.program) name c.graph.byteData xs n policy = some out) := by
  obtain ⟨r,bs⟩ := out
  have lookup : (Origin.program c.original).find name = some c.lexical.entry.defn := c.lexical.entry.body
  have e : src.map Origin.program = .ok (Origin.program c.original) := by simp [c.resolved,Except.map]
  simp only [c.built,e,bind,Except.bind,c.prepared.invokes,computed lookup]
  exact invocation c abi valid

theorem observed_given (c : Certificate src compiled name target nominal)
    (valid : nominal → accepted (src.map Origin.program) name xs) :
    (∃ n, (compiled >>= fun graph => runHostObserved graph target xs n policy) = .ok out) ↔
      (∃ n, evaluate (src.map Origin.program) name c.lexical.entry.proc.decl c.graph.byteData xs n policy = some out) :=
  publishes c (fun out => reported_iff c.lexical.entry.valid.abi out) valid

theorem observed_iff (c : Certificate src compiled name target) :
    (∃ n, (compiled >>= fun graph => runHostObserved graph target xs n policy) = .ok out) ↔
      (∃ n, evaluate (src.map Origin.program) name c.lexical.entry.proc.decl c.graph.byteData xs n policy = some out) :=
  observed_given c (by simp)

end ViveProofs.Scheduling.Lexical.Host
