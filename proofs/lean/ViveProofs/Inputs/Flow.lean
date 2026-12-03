-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Contract
import ViveProofs.Inputs.Dependencies
import Vive.Core.Reference.Provider.Execution

/-! The external obligations of one retained input concern only
    the provider positions to which that input can be forwarded. -/
namespace ViveProofs.Inputs
open Vive.Core Reference
open FormalPlan (Edge)

inductive Flow (g : Checked) (at_ : Edge) : Edge → Prop
  | root : Flow g at_ at_
  | pass (path : Flow g at_ (n,i)) (proc : g.findProc? n = some q) (call : Sends q i next) : Flow g at_ next

variable {root : Edge}

theorem Flow.advance {pc : Nat} (m : Flow g root (n,i)) (proc : g.findProc? n = some q)
    (site : q.code[pc]? = some (.step (.call name ts args ws) yes no)) (pos : (i,j) ∈ args.zipIdx) :
    Flow g root (name,j) := by
  apply m.pass proc
  have present : (.step (.call name ts args ws) yes no : Instr) ∈ q.code.toList :=
    List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using site)
  exact ⟨_,_,_,_,_,present,List.mk_mem_zipIdx_iff_getElem?.mp pos⟩

theorem Flow.allowed (d : Distinct g) {k : Kind} (issued : k.allow g root) (m : Flow g root x) : k.allow g x := by
  induction m with
  | root => exact issued
  | pass _ proc site ih =>
    obtain ⟨_,_,_,_,_,op,pos⟩ := site
    exact (((k.accepted d proc).mp ih).2 _ op _ pos).1

theorem Flow.retained (d : Distinct g) {k : Kind} (issued : k.allow g root) (m : Flow g root (name,pos)) :
    pos ∈ (InputPlan.analyze g).getD name [] := (retained_iff d).mpr (k.published (m.allowed d issued))

def Honors (g : Checked) : Provider.Supply :=
  fun decl xs _ ys => ∀ i ∈ (InputPlan.analyze g).getD decl.name [], ys[i]? = xs[i]?

def Preserves (g : Checked) (root : Edge) : Provider.Supply :=
  fun decl xs _ ys => ∀ i, Flow g root (decl.name,i) → ys[i]? = xs[i]?

def Supplies (g : Checked) (o : Provider.Oracle σ) (root : Edge) := Provider.Supplies g o (Preserves g root)

theorem supplies (d : Distinct g) {k : Kind} (ok : k.allow g root) (contract : Provider.Supplies g o (Honors g)) :
    Supplies g o root :=
  fun n q leaf found native xs m state res after value i live =>
    contract n q leaf found native xs m state res after value i (live.retained d ok)

def Local (g : Checked) (root : Edge) := ∀ n i q, Flow g root (n,i) → g.findProc? n = some q → q.decl.nativeLeaf = none

theorem Local.supplies (h : Local g root) (o : Provider.Oracle σ) : Supplies g o root := by
  intro n q leaf found native _ _ _ _ _ _ i m
  have read : g.findProc? n = some q := by rw [Checked.findProc?_eq]; exact Provider.resolved found
  have name : q.decl.name = n := eq_of_beq (List.find?_some (p := fun r : CheckedProc => r.decl.name == n) (Provider.resolved found))
  rw [name] at m
  rw [h n i q m read] at native
  cases native

end ViveProofs.Inputs
