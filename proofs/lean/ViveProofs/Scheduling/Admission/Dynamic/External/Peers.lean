-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Portable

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
open Interference (Independent Commute bodies eachGate Member)
open Confluence (Thread Job)
open Provider.Replay (Request request?)
variable {poll : Poller σ}

abbrev Peers := NativeLeaf → NativeLeaf → Bool

def together (r : Peers) (ls rs : List CheckedProc) :=
  let leaves_ (qs : List CheckedProc) := qs.filterMap (·.decl.nativeLeaf)
  (leaves_ ls).all fun l => (leaves_ rs).all (r l)

def shared (p : Checked) (r : Peers) := eachGate p fun site =>
  (bodies p site.left.name).toOption.any fun l => (bodies p site.right.name).toOption.any (together r l)

def Cooperate (poll : Poller σ) (r : Peers) := ∀ a b, r a b → Joint poll a b

private theorem native {a : Thread} (closure : bodies p name = .ok qs) (entry_ : Machine.findProc p name = .ok q)
    (live : Hosted.Visits src p names policy q args t) (mem : a ∈ leaves (job t)) (req : Request p a.frame) :
    req.leaf ∈ qs.filterMap (·.decl.nativeLeaf) := by
  have first_ : Member p name q := ⟨name,.root List.mem_cons_self,entry_⟩
  have child := (Member.leaves live first_ a mem).invokes req.site req.found
  exact List.mem_filterMap.mpr ⟨_,child.included closure,req.native⟩

/-- Every single-step alternative in two active subtrees
    commutes with the other's alternative, including possible
    simultaneous polls and intervening mutable edits. -/
theorem shared.stable (h : shared p r) (joint_ : Cooperate poll r) (port : Portable poll)
    (tree : Hosted.Visits src p names policy q args t) (base : Independent (action p cfg policy) (m,bits) (job t)) :
    Independent ((engine poll).action p cfg policy) (m,bits,host) (job t) := by
  induction tree with
  | active | done => trivial
  | @joining _ _ _ gate _ _ _ _ _ live site lf rf l rr il ir =>
    refine ⟨il base.1,ir base.2.1,?_⟩
    have grant := eachGate.lookup h live.site.known site
    intro a ha b hb
    cases L : (engine poll).ask p a.frame <;> cases R : (engine poll).ask p b.frame
    · exact commute L R (base.2.2 a ha b hb)
    · rename_i right
      exact Commute.symm (port.commute right.1 L)
    · rename_i left
      exact port.commute left.1 R
    · rename_i left right
      cases lqs : bodies p gate.left.name <;> simp only [lqs,Except.toOption,Option.any] at grant
      · contradiction
      cases rqs : bodies p gate.right.name <;> simp only [rqs,Except.toOption,Option.any] at grant
      · contradiction
      have lhs := native lqs lf l ha left.1
      have rhs := native rqs rf rr hb right.1
      have valid := List.all_eq_true.mp (List.all_eq_true.mp grant _ lhs) _ rhs
      intro _ _ _ _ x y
      exact Joint.commute left.1 right.1 (joint_ _ _ valid) port x y

end ViveProofs.Scheduling.Admission.Dynamic.External
