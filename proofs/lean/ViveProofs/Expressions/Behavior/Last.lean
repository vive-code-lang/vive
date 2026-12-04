-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Recording

/-! A maximal finite observation ends in a machine return, an
    explicit fault, or a blocked configuration. Keep the physical
    result and world together while comparing two such executions. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

open ViveProofs.Divergence (Configuration Continues Diverges)
variable {o : Provider.Oracle σ} {s : Configuration σ}

inductive Last (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) :
    Configuration σ → Option Machine.Stop → World σ → Prop where
  | stop (run : Provider.Step g policy o a.frame a.stack a.memory a.host (.stop term mem) h) :
      Last g policy o a (some term) (mem,h)
  | blocked (wait : Provider.Blocked g policy o a.frame a.stack a.memory a.host) :
      Last g policy o a none (a.memory,a.host)
  | next (move : Continues g policy o a b) (rest : Last g policy o b out z) : Last g policy o a out z

namespace Last
theorem raw (r : Last g policy o s term z) :
    match term with
    | some v => Provider.Execution g policy o s.frame s.stack s.memory s.host v z.1 z.2
    | none => Provider.Interrupted g policy o s.frame s.stack s.memory s.host .blocked z.1 z.2 := by
  induction r with
  | stop h => exact .stop h
  | blocked h => exact ⟨0,.blocked h⟩
  | @next _ _ out _ move _ ih => cases out <;> first | exact Provider.Interrupted.next move ih | exact Provider.Execution.next move ih

theorem execution (r : Provider.Execution g policy o f ks m h term z u) : Last g policy o ⟨f,ks,m,h⟩ (some term) (z,u) := by
  induction r with
  | stop s => exact .stop s
  | next t _ ih => apply Last.next _ ih; exact t

private theorem interrupted (r : Provider.Interrupts g policy o n f ks m h cause z u) (is_ : cause = .blocked) :
    Last g policy o ⟨f,ks,m,h⟩ none (z,u) := by
  induction r with
  | fault => cases is_
  | blocked h => exact .blocked h
  | next t _ ih => apply Last.next _ (ih is_); exact t

theorem stuck (r : Provider.Interrupted g policy o f ks m h .blocked z u) :
    Last g policy o ⟨f,ks,m,h⟩ none (z,u) := by
  obtain ⟨_,h⟩ := r
  exact interrupted h rfl

private theorem agree (fixed : Provider.Functional o) (h : Provider.Step g policy o f ks m x q y)
    (t : Provider.Step g policy o f ks m x q' y') : q = q' ∧ y = y' :=
  (h.comparison t).resolve_right (fun c => c.disagrees fixed)

private theorem joined {a b : Configuration σ} (fixed : Provider.Functional o)
    (h : Continues g policy o s a) (v : Continues g policy o s b) : a = b := by
  cases a; cases b
  obtain ⟨e,h⟩ := agree (o := o) fixed h v
  cases e; cases h; rfl

theorem unique (fixed : Provider.Functional o) (h : Last g policy o s a w) (k : Last g policy o s b z) :
    a = b ∧ w = z := by
  induction h generalizing b z with
  | stop a =>
    cases k with
    | stop b => obtain ⟨e,t⟩ := agree (o := o) fixed a b; cases e; cases t; exact ⟨rfl,rfl⟩
    | blocked h => exact (h a).elim
    | next go _ => cases (agree (o := o) fixed a go).1
  | blocked no =>
    cases k with
    | stop h => exact (no h).elim
    | blocked _ => exact ⟨rfl,rfl⟩
    | next t _ => exact (no t).elim
  | next h _ ih =>
    cases k with
    | stop b => cases (agree (o := o) fixed h b).1
    | blocked no => exact (no h).elim
    | next t later => cases joined (o := o) fixed h t; exact ih later

theorem finite (fixed : Provider.Functional o) (h : Last g policy o s a w) : ¬Diverges g policy o s := by
  induction h with
  | stop t => intro div; obtain ⟨_,go,_⟩ := div.tail; cases (agree (o := o) fixed t go).1
  | blocked no => intro div; obtain ⟨_,go,_⟩ := div.tail; exact no go
  | next t _ ih =>
    intro div; obtain ⟨_,go,rest⟩ := div.tail
    cases joined (o := o) fixed t go; exact ih rest

theorem exhaustive : (∃out z, Last g policy o s out z) ∨ Diverges g policy o s := by
  let waiting := fun a => ¬∃ out z, Last g policy o a out z
  by_cases has : ∃ out z, Last g policy o s out z
  · exact .inl has
  right
  apply Diverges.coinduct (live := waiting) has
  rintro a h
  by_cases step : ∃ out x, Provider.Step g policy o a.frame a.stack a.memory a.host out x
  · obtain ⟨out,x,go⟩ := step
    cases out with
    | stop => exact (h ⟨_,_,.stop go⟩).elim
    | next f ks m =>
      refine ⟨⟨f,ks,m,x⟩,go,?_⟩
      rintro ⟨_,_,last⟩
      refine h ⟨_,_,.next ?_ last⟩
      exact go
  · exact (h ⟨_,_,.blocked (fun t => step ⟨_,_,t⟩)⟩).elim

end Last

end ViveProofs.Expressions.Behavior
