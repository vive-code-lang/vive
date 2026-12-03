-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Calls
import ViveProofs.Concurrency.Interference.Release

/-! Each pair of concurrent leaves has a nearest enclosing dispatch.
    One purely local arm can run beside any admitted arm. Two readers
    preserve the shared store. Two writing arms use byte isolation. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference Interleaving
open Confluence (Thread thread job)

def Arms (stores : Bool) (ls rs : List CheckedProc) (records : List Record) :=
  part ls frameOnly = true ∨ part rs frameOnly = true ∨
    (part ls readOnly = true ∧ part rs readOnly = true) ∨
    (group ls (releaseOnly records) = true ∧ group rs (releaseOnly records) = true) ∨
    (stores = true ∧ part ls Confluence.instruction = true ∧ part rs Confluence.instruction = true)

instance (stores l r records) : Decidable (Arms stores l r records) := by unfold Arms; infer_instance

def suitable (p : Checked) (stores : Bool) (site : Parallel.Site) :=
  match bodies p site.left.name, bodies p site.right.name with
  | .ok ls, .ok rs => decide (Arms stores ls rs p.records)
  | _, _ => false

def gates (p : Checked) (stores : Bool) := p.procs.all fun q => (List.range q.code.size).all fun pc =>
  (Parallel.site q pc).toOption.all (suitable p stores)

theorem gates.armed {q : CheckedProc} (check : gates p stores) (known : Hosted.Registered p names q)
    (gate : Parallel.site q pc = .ok site) :
    ∃ ls rs, bodies p site.left.name = .ok ls ∧ bodies p site.right.name = .ok rs ∧ Arms stores ls rs p.records := by
  obtain ⟨name,_,found⟩ := known
  have member := List.mem_of_find?_eq_some (Checked.findProc?_eq _ _ ▸ found)
  have proc := List.all_eq_true.mp check q member
  have loc := (ParallelReturn.site_calls _ _ _ gate).2.1
  have can := List.all_eq_true.mp proc pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp loc).1)
  simp only [gate,Except.toOption,Option.all_some,suitable] at can
  split at can
  · rename_i _ _ l r
    exact ⟨_,_,l,r,of_decide_eq_true can⟩
  · contradiction

private theorem Pairs.left (p : Pairs rule (.joining caller site cut l r)) : Pairs rule l := by
  intro xs ys _ _ x y ne
  exact p (xs := false::xs) (ys := false::ys) x y (by simp [ne])

private theorem Pairs.right (p : Pairs rule (.joining caller site cut l r)) : Pairs rule r := by
  intro xs ys _ _ x y ne
  exact p (xs := true::xs) (ys := true::ys) x y (by simp [ne])

private theorem Pairs.across (p : Pairs rule (.joining caller site cut l r))
    (a : x ∈ leaves (job l)) (b : y ∈ leaves (job r)) : rule x y := by
  obtain ⟨xs,_,hit,rfl⟩ := locate a
  obtain ⟨ys,_,take,rfl⟩ := locate b
  exact p (xs := false::xs) (ys := true::ys) hit take (by simp)

theorem gates.independent (whole : gates p stores) (tree : Hosted.Visits src p names policy q args t)
    (ok : stores = true → Pairs (Compatible m) t) : Independent (advance p cfg policy) m (job t) := by
  induction tree with
  | active | done => trivial
  | joining live site left right l r il ir =>
    refine ⟨il (fun h => Pairs.left (ok h)),ir (fun h => Pairs.right (ok h)),?_⟩
    obtain ⟨ls,rs,hl,hr,rule⟩ := gates.armed whole live.site.known site
    intro a ha b hb
    rcases rule with localL | localR | ⟨readL,readR⟩ | ⟨releaseL,releaseR⟩ | ⟨write,writeL,writeR⟩
    · exact Commute.only (part.schedule hl left l localL ha)
    · exact Commute.symm (Commute.only (part.schedule hr right r localR hb))
    · exact Commute.reads (part.schedule hl left l readL ha) (part.schedule hr right r readR hb)
    · exact Commute.releases (group.schedule hl left l releaseL ha) (group.schedule hr right r releaseR hb)
        (typed l _ ha) (typed r _ hb)
    · exact Commute.stores (part.schedule hl left l writeL ha) (part.schedule hr right r writeR hb) (Pairs.across (ok write) ha hb)

theorem paired {scope : Hosted.Certificate src p name} (profile : inventory p allowed) (whole : gates p false)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (ready : Runnable.Progress p cfg policy scope.proc args m Hosted.closed () (fun _ _ => true)) :
    Connection (Source.entry p cfg policy scope.proc args m) := by
  refine ⟨ready,?_⟩
  rintro _ ⟨_,_,_,ran,rfl⟩
  have live := visits (scope := scope) typed ran
  obtain ⟨clean,active⟩ := known live
  exact ⟨clean,fun a h => (active a h).accepts profile,gates.independent whole live (by intro bad; contradiction)⟩

end ViveProofs.Concurrency.Interference
