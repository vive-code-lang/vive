-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Sites

/-! Check only the procedures at or below a given dispatch arm when
    reasoning about effects that could interleave with its sibling.
    The ordinary call graph already includes both armed calls. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference Interleaving
open FrameOccupancy.Composition (callees)
open Vive.Analysis.Reachable (reachableFromRoots reachableFromRoots_exact Reach)
open Confluence (Thread job)

def bodies (p : Checked) (name : String) : Result (List CheckedProc) := do
  let names ← reachableFromRoots [name] (callees p)
  return names.filterMap p.findProc?

def Member (p : Checked) (root : String) (q : CheckedProc) :=
  ∃ name, Reach [root] (callees p) name ∧ Machine.findProc p name = .ok q

theorem Member.included (m : Member p root q) (run : bodies p root = .ok qs) : q ∈ qs := by
  obtain ⟨names,walk,last⟩ := Result.bind_ok run
  cases last
  obtain ⟨name,reached,found⟩ := m
  have listed := ((reachableFromRoots_exact walk).2.1 name).mpr reached
  exact List.mem_filterMap.mpr ⟨name,listed,Checked.findProc?_eq p name ▸ procedure found⟩

theorem Member.invokes {parent : CheckedProc} {pc : Nat} (seen : Member p name parent)
    (here : parent.code[pc]? = some (.step (.call target ts xs ws) y n)) (child : Machine.findProc p target = .ok q) :
    Member p name q := by
  obtain ⟨owner,reached,found⟩ := seen
  let children := (callees p owner).toOption.getD []
  have calls : callees p owner = .ok children := by simp [children,callees,found,bind,Except.bind,pure,Except.pure,Except.toOption]
  refine ⟨target,.step reached calls ?_,child⟩
  simp only [children,callees,found,bind,Except.bind,pure,Except.pure,Except.toOption,Option.getD_some]
  have item : (.step (.call target ts xs ws) y n : Instr) ∈ parent.code.toList := List.mem_of_getElem? (by simpa using here)
  exact List.mem_filterMap.mpr ⟨_,item,rfl⟩

private theorem Member.pending (root : Member p name q) (calls : Provider.SavedPath p policy supplied q args child ins stack) :
    Member p name child := by
  induction calls with
  | root => exact root
  | push _ _ site _ found _ ih =>
    exact ih.invokes site (by simp [Machine.findProc,Checked.findProc?_eq,found,pure,Except.pure])

private theorem Member.leaves (tree : Hosted.Visits src p names policy q args t) (root : Member p name q) :
    ∀ a ∈ leaves (job t), Member p name a.frame.proc := by
  induction tree with
  | active h =>
    intro x hx
    cases List.mem_singleton.mp hx
    exact root.pending h.history.choose_spec.1
  | done => simp [job,Interference.leaves]
  | joining a site l r _ _ il ir =>
    have parent := root.pending a.history.choose_spec.1
    obtain ⟨_,_,⟨_,lhs⟩,_,rhs,_⟩ := ParallelReturn.site_calls _ _ _ site
    exact fun x hx => (List.mem_append.mp hx).elim (il (parent.invokes lhs l) x) (ir (parent.invokes rhs r) x)

def group (arms : List CheckedProc) (mode : Proc → Instr → Bool) := arms.all fun q => q.code.all (mode q.decl)

theorem group.schedule (taken : bodies p name = .ok qs) (first : Machine.findProc p name = .ok q)
    (tree : Hosted.Visits src p names policy q args t) (ok : group qs mode) (here : a ∈ leaves (job t)) :
    accepts a mode := by
  have root : Member p name q := ⟨name,.root List.mem_cons_self,first⟩
  have rule := List.all_eq_true.mp ok _ ((Member.leaves tree root a here).included taken)
  have pc := ((known tree).2 a here).2
  simp only [accepts,getElem?_pos a.frame.proc.code a.frame.pc pc,Option.any_some]
  exact Array.all_eq_true.mp rule _ _

def part (arms : List CheckedProc) (mode : Instr → Bool) := arms.all fun q => q.code.all mode

theorem part.schedule (taken : bodies p name = .ok qs) (first : Machine.findProc p name = .ok q)
    (tree : Hosted.Visits src p names policy q args t) (ok : part qs mode) (here : a ∈ leaves (job t)) :
    accepts a (fun _ => mode) :=
  group.schedule (mode := fun _ => mode) taken first tree ok here

def eachGate (p : Checked) (ok : Parallel.Site → Bool) := p.procs.all fun q => (List.range q.code.size).all fun pc =>
  (Parallel.site q pc).toOption.all ok

theorem eachGate.member {q : CheckedProc} (check : eachGate p rule) (member : q ∈ p.procs)
    (gate : Parallel.site q pc = .ok site) : rule site = true := by
  have proc := List.all_eq_true.mp check q member
  have loc := (ParallelReturn.site_calls _ _ _ gate).2.1
  have can := List.all_eq_true.mp proc pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp loc).1)
  simpa only [gate,Except.toOption,Option.all_some] using can

theorem eachGate.lookup {q : CheckedProc} (check : eachGate p rule) (known : Hosted.Registered p names q)
    (gate : Parallel.site q pc = .ok site) : rule site = true := by
  obtain ⟨name,_,found⟩ := known
  exact eachGate.member check (List.mem_of_find?_eq_some (Checked.findProc?_eq _ _ ▸ found)) gate

end ViveProofs.Concurrency.Interference
