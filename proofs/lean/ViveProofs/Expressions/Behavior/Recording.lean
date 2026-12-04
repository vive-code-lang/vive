-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Spec

/-! Instrument a provider with its completed receipts. Forgetting
    the list recovers the original finite observations. Every
    such observation admits a list, including a query reached
    before the provider supplies its reply. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

variable {o : Provider.Oracle σ}

private theorem lift_ (p : Provider.Prefix g policy o q xs m h f ks mem u) :
    ∃ log, Provider.Prefix g policy (logging o) q xs m (h,[]) f ks mem (u,log) := by
  induction p with
  | begin => exact ⟨[],.begin⟩
  | next _ s ih =>
    obtain ⟨log,head⟩ := ih
    obtain ⟨ys,move⟩ := s.withLog contents log
    exact ⟨ys,head.next move⟩

private theorem forget (p : Provider.Prefix g policy (logging o) q xs m h f ks mem u) :
    Provider.Prefix g policy o q xs m h.1 f ks mem u.1 := by
  induction p with
  | begin => exact .begin
  | next _ s ih => exact ih.next s.forgetLog

private theorem blocked (xs : Log σ) :
    Provider.Blocked g policy (logging o) f ks mem (s,xs) ↔ Provider.Blocked g policy o f ks mem s := by
  constructor
  · intro none _ _ step
    obtain ⟨ys,h⟩ := step.withLog contents xs
    exact none h
  · exact fun none {_ _} step => none step.forgetLog

private theorem interrupted : Provider.Interrupted g policy o (Machine.frame q xs) [] m h cause n k ↔
    ∃ log, Provider.Interrupted g policy (logging o) (Machine.frame q xs) [] m (h,[]) cause n (k,log) := by
  cases cause with
  | fault msg =>
    simp only [Provider.Interrupted.fault_iff]
    exact Provider.Execution.log_iff contents []
  | blocked =>
    simp only [Provider.Interrupted.blocked_iff]
    constructor
    · rintro ⟨f,ks,h,end_⟩
      obtain ⟨ys,k⟩ := lift_ h
      exact ⟨ys,f,ks,k,(blocked ys).mpr end_⟩
    · rintro ⟨ys,f,ks,k,end_⟩
      exact ⟨f,ks,forget k,(blocked ys).mp end_⟩

private theorem asked {z : World σ} : Pending g policy o (Protocol.atRequest key args z) q xs m h ↔
    ∃ log, Pending g policy (logging o) (Protocol.atRequest key args (recorded z log)) q xs m (h,[]) := by
  constructor
  · rintro ⟨f,ks,mem,k,path,_,_,_,_,_,_,_,_,fetch,prep,_,_,found,leaf,a,b,c⟩
    obtain ⟨log,walk⟩ := lift_ path
    exact ⟨log,f,ks,mem,(k,log),walk,_,_,_,_,_,_,_,_,fetch,prep,_,_,found,leaf,a,b,congrArg (recorded · log) c⟩
  · rintro ⟨log,f,ks,mem,k,path,_,_,_,_,_,_,_,_,fetch,prep,_,_,found,leaf,a,b,c⟩
    exact ⟨f,ks,mem,k.1,forget path,_,_,_,_,_,_,_,_,fetch,prep,_,_,found,leaf,a,b,congrArg (fun w : World (σ × Log σ) => (w.1,w.2.1)) c⟩

theorem finite_iff (e : End α) : finite g policy o q ports w e z ↔ ∃ log, reference g policy o q ports w (.at_ log e z) := by
  cases e with
  | fault | blocked => exact interrupted
  | request => exact asked
  | result v =>
    constructor
    · rintro ⟨ok,slots,out,run⟩
      obtain ⟨log,done⟩ := run.withLog contents []
      exact ⟨log,ok,slots,out,done⟩
    · rintro ⟨log,ok,slots,out,run⟩
      exact ⟨ok,slots,out,run.forgetLog⟩

theorem infinite_iff {ports : Interface α} {w : World σ} : ViveProofs.Divergence.Diverges g policy o ⟨Machine.frame q ports.args,[],w.1,w.2⟩ ↔
    ∃ t, reference g policy o q ports w (.forever t) :=
  History.Physical.all

end ViveProofs.Expressions.Behavior
