-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Groups.History

namespace ViveProofs.Scheduling.Admission.Groups
open Vive.Core Reference

open Order (Chain decisions)
open Vive.Compiler.Correspondence.Tasks.History (Stamp Portion)
open Interleaving

private theorem reached {w : Order.Watch} (h : Saw log a b) (track : w (point a)) : (a.frame.proc,b) ∈ decisions log w := by
  unfold point at track
  obtain ⟨s,m,at_,g,rfl⟩ := h
  exact List.mem_filterMap.mpr ⟨s,m,by simp [Order.ballot,at_,Order.choice,g,track]⟩

private theorem members {plan : Order.Plan p w} (h : Chain plan n vs) (hit : (q,b) ∈ vs) :
    q ∈ p.procs ∧ conditional q := by
  induction h with
  | empty => simp at hit
  | declined ok => cases List.mem_singleton.mp hit; exact ⟨ok.1.2,ok.2.1⟩
  | issued ok _ ih =>
    rcases List.mem_cons.mp hit with eq | next
    · cases eq; exact ⟨ok.1.2,ok.2.1⟩
    · exact ih next

/-- For every dispatch location there is a chain observing it.
    Different locations may use different chains. -/
def Observed (p : Checked) (log : List Stamp) :=
  ∀ pt, ∃ (watch : Order.Watch) (plan : Order.Plan p watch) (n : Nat), watch pt ∧ Chain plan n (decisions log watch)

theorem Observed.coherent (h : Observed p log) : Coherent p log where
  linked := by
    intro a b have_
    obtain ⟨_,_,_,track,chain⟩ := h (point a)
    exact members chain (reached have_ track)
  decisions := by
    intro a b x y have_ seen same
    obtain ⟨w,_,_,track,chain⟩ := h (point a)
    have other : w (point x) := same ▸ track
    have l := chain.matchesKey (reached have_ track)
    have r := chain.matchesKey (reached seen other)
    have eq : a.frame.proc.decl.name = x.frame.proc.decl.name := congrArg Prod.fst same
    rw [Mask.rejects_all,(members chain (reached have_ track)).2,eq] at l
    rw [Mask.rejects_all,(members chain (reached seen other)).2] at r
    exact l.symm.trans r

theorem coherent {plan : Order.Plan p} (h : Chain plan n (decisions log)) : Coherent p log :=
  Observed.coherent (fun _ => ⟨_,plan,n,rfl,h⟩)

def Stable (p : Checked) (q : CheckedProc) :=
  ∀ {args mem path log u}, Portion p path (Runnable.boot q args mem).1 log u → Coherent p log

theorem stable (plan : Order.Plan p) (entry : p.findProc? name = some q) : Stable p q := by
  have found : Machine.findProc p name = .ok q := by unfold Machine.findProc; rw [entry]
  intro args mem path log u run
  exact coherent (plan := plan) (Order.collect run (.active (Order.Cursor.entry found (.inr rfl))))

end ViveProofs.Scheduling.Admission.Groups
