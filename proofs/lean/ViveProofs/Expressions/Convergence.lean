-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Reader
import ViveProofs.Expressions.HostContracts
import Vive.Core.Reference.Fuel

/-! A lexical descent certificate eliminates every infinite execution,
    independently of the supplied inputs and external choices. An
    admitted invocation with responsive providers has a finite result.
    For a closed worker the ordinary interpreter reproduces that result
    at every sufficiently large instruction budget. -/
namespace ViveProofs.Expressions.Convergence
open Vive.Core Vive.Compiler.Correspondence

open Reference Lexical
open Borrowed (Actuals)
open Termination (Settled Ranking)
open Region.Reference (World)

def Ranked (source : Result Borrowed.Program) (name : String) := ∃ p, source = .ok p ∧ Settled p name

def certify (src : Result Borrowed.Program) (name : String) (depth : Nat) (r : Ranking := Termination.simple) : Result (PLift (Ranked src name)) :=
  match src with
  | .error why => .error why
  | .ok p => (Termination.certify p name depth r).map (fun c => ⟨p,rfl,c.down⟩)

structure Total (behavior : Protocol.Observation σ → Prop) : Prop where
  result : ∃ v z, behavior (.result v z)
  finite : ¬behavior .diverges
  progress : ¬behavior .blocked
  safe : ∀ msg z, ¬behavior (.fault msg z)

theorem Total.transfer (h : Total a) (same : ∀ obs, a obs ↔ b obs) : Total b := by
  have eq := funext (fun obs => propext (same obs))
  exact eq ▸ h

variable {α : Type} {name target : String} {xs : Actuals} {built : Result Checked} {source : Result Borrowed.Program}
    {oracle : Provider.Oracle σ} {nominal enabled : Bool} {meaning : α → Borrowed.Program} {src : Result α}
    {fmt : α → Encoding}

theorem Ranked.finite (h : Ranked source name) : ¬Protocol.source source name enabled policy oracle xs world .diverges := by
  obtain ⟨p,read,end_⟩ := h
  simp only [Protocol.source,read,Except.ok.injEq,exists_eq_left',Protocol.lexical]
  exact end_.no_infinite

theorem Ranked.result (h : Ranked source name) (r : ∃ p, source = .ok p ∧ SmallStep.Ready ((p.serial policy).on (.host enabled oracle)) name xs world) :
    Total (Protocol.source source name enabled policy oracle xs world) := by
  obtain ⟨p,read,ready⟩ := r
  obtain ⟨_,found,proof⟩ := h
  cases Except.ok.inj (read.symm.trans found)
  obtain ⟨v,z,done⟩ := proof.finite ready
  refine ⟨⟨v,z,p,read,SmallStep.returns_iff.mpr done⟩,?_,?_,?_⟩
  · exact Ranked.finite ⟨p,read,proof⟩
  · rintro ⟨_,h,run⟩
    cases Except.ok.inj (read.symm.trans h)
    exact SmallStep.unstalled.mpr ready run
  · rintro _ _ ⟨_,_,bad⟩; exact bad

variable (c : Views.Translation meaning src built name target enabled nominal fmt)
    (end_ : Ranked (src.map meaning) name)
    (input : Execution.Accepted (src.map meaning) name xs nominal)
    (host : enabled → HostFrame.conforms c.graph oracle)
include c end_ input host

theorem finite : ¬Protocol.deployed built target (fmt c.front) policy oracle xs world .diverges := by
  rw [←Protocol.compiled_iff c input host]
  exact end_.finite

theorem total (responds : enabled → SmallStep.Responsive c.graph oracle) :
    Total (Protocol.deployed built target (fmt c.front) policy oracle xs world) := by
  have r : SmallStep.Ready (((meaning c.front).serial policy).on (.host enabled oracle)) name xs world := SmallStep.hosted_ready (policy := policy) (world := world) c.lexical ((Execution.accepted_iff c).mp input) host responds
  exact (end_.result ⟨_,c.original,r⟩).transfer (fun _ => Protocol.compiled_iff c input host)

omit c host in
theorem stable (w : Views.Translation meaning src built name target false nominal fmt) :
    ∃ n v slots last, SmallStep.Returns ((meaning w.front).serial policy) name xs mem v last ∧
      Borrowed.output w.lexical.entry.profile xs v slots ∧ ∀ fuel ≥ n,
        Machine.exec w.graph policy fuel (Borrowed.start w.lexical.entry.proc xs (resultWidth w.lexical.entry.proc)) [] mem =
          .ok (.returned ((fmt w.front).flag v) slots,last) := by
  have ok := (Execution.accepted_iff w).mp input
  obtain ⟨_,hit,ranked⟩ := end_
  cases Except.ok.inj (w.original.symm.trans hit)
  have finite_ : ¬SmallStep.Diverges ((meaning w.front).serial policy) name xs mem := ranked.no_infinite (admit := ((meaning w.front).serial policy).grant) (c := .closed)
  rw [Progress.budgets ok] at finite_
  obtain ⟨fuel,not_⟩ := Classical.not_forall.mp finite_
  rcases Progress.outcome ok fuel with bad|⟨v,slots,last,done,src,eq⟩
  · exact (not_ bad).elim
  · exact ⟨fuel,v,slots,last,src,eq,fun _ n => Machine.exec_mono done n⟩

omit c end_ input host in
theorem hosted {meaning : Clients.Sources → Borrowed.Program} {fmt : Clients.Sources → Encoding}
    (w : Views.Translation meaning read_ built name target true nominal fmt) (checked : HostContracts.Covers w.front w.graph)
    (ranked : Ranked (read_.map meaning) name) (args : Execution.Accepted (read_.map meaning) name xs nominal)
    (native : HostContracts.Conforms read_ oracle) (answers : HostContracts.Responsive read_ oracle) :
    Total (Protocol.deployed built target (fmt w.front) policy oracle xs world) :=
  total w ranked args (fun _ => checked.physical w.resolved native) (fun _ => checked.available w.resolved answers)

end ViveProofs.Expressions.Convergence
