-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Active
import ViveProofs.Scheduling.Admission.Dynamic.Single

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Interference (bodies eachGate Member Independent Commute)
open Confluence (Thread Job)
variable {poll : Poller σ}

def internalGraph (p : Checked) (name : String) := (bodies p name).toOption.any (·.all (·.decl.nativeLeaf.isNone))

/-- The caller may access a shared external provider between
    forks. Neither child can reach a native request. -/
def outside (p : Checked) := eachGate p fun fork => internalGraph p fork.left.name && internalGraph p fork.right.name

theorem internalGraph.local_ (h : internalGraph p name) (member : Member p name q) : q.decl.nativeLeaf.isNone := by
  cases reach : bodies p name <;> simp only [internalGraph,reach,Except.toOption,Option.any] at h
  · contradiction
  exact List.all_eq_true.mp h _ (member.included reach)

theorem internalGraph.quiet (no : internalGraph p name) (entry_ : Machine.findProc p name = .ok q)
    (tree : Hosted.Visits src p names policy q args t) (mem : a ∈ leaves (job t)) : (engine poll).ask p a.frame = none := by
  cases (engine poll).ask p a.frame
  · rfl
  rename_i pair
  let req := pair.1
  have from_ : Member p name q := ⟨name,.root List.mem_cons_self,entry_⟩
  have deny := internalGraph.local_ no ((Member.leaves tree from_ a mem).invokes req.site req.found)
  rw [req.native] at deny
  cases deny

theorem implicit_ {a : Thread} (quiet : (engine poll).ask p a.frame = none) :
    (engine poll).action p cfg policy a (m,b,h) = .ok (u,n,r,k) ↔ action p cfg policy a (m,b) = .ok (u,n,r) ∧ k = h := by
  rw [Engine.action,quiet]
  unfold action
  change ((Interference.advance p cfg (mode policy a.frame b) a m).map
    (fun val => (val.1,val.2,(engine poll).after a.frame (b,h)))) = _ ↔ _
  dsimp only
  cases v : Interference.advance p cfg (mode policy a.frame b) a m <;>
    simp [Except.map,after,consume,and_assoc,eq_comm]

theorem commute {a c : Thread} (left : (engine poll).ask p a.frame = none) (right : (engine poll).ask p c.frame = none)
    (base : Commute (action p cfg policy) a c (m,b)) : Commute ((engine poll).action p cfg policy) a c (m,b,h) := by
  rintro u v ⟨n,r,x⟩ ⟨z,q,k⟩ go ga
  obtain ⟨one,rfl⟩ := (implicit_ left).mp go
  obtain ⟨two,rfl⟩ := (implicit_ right).mp ga
  obtain ⟨⟨o,w⟩,L,R⟩ := base one two
  exact ⟨(o,w,_),(implicit_ right).mpr ⟨L,rfl⟩,(implicit_ left).mpr ⟨R,rfl⟩⟩

theorem stable (loan : outside p) (tree : Hosted.Visits src p names policy q args t)
    (base : Independent (action p cfg policy) (m,bits) (job t)) :
    Independent ((engine poll).action p cfg policy) (m,bits,h) (job t) := by
  induction tree with
  | active | done => trivial
  | joining live place lf rf l r il ir =>
    refine ⟨il base.1,ir base.2.1,?_⟩
    obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp (eachGate.lookup loan live.site.known place)
    intro a ha b hb
    exact commute (internalGraph.quiet L lf l ha) (internalGraph.quiet R rf r hb) (base.2.2 a ha b hb)

end ViveProofs.Scheduling.Admission.Dynamic.External
