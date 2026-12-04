-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ordinal.Fence

/-! A live C label carries a source path from the preheader
    which admitted this copy. The fence check excludes entrances
    that skip the preheader, including a return from a callee. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive.Core Reference Native.ViewC.Ordinal

open Vive.C.Views (Worker Block)
open Vive.C.Views.Control (Attached name)
open Vive.Core.Native.ViewC.Ordinal
variable {q : CheckedProc} {w : Worker} {b : Block}


namespace Running

theorem begin_ (q : CheckedProc) (w : Worker) (policy : RunPolicy) (s : Slots) : Running q w policy w.entry 0 s cs :=
  fun r mem => False.elim (r.start mem)

theorem choose (old : Running q w policy loc pc s cs) (here : Attached w loc pc) (size : q.decl.slots.length ≤ s.size)
    (fetch : w.fetch loc = some b) (edge : dst ∈ b.targets) (ordinary : ∀ o, b ≠ .opening o)
    (enabled : ∀ r : Region q w, b = .preheader r.gate → dst = r.gate.yes → Admitted r.spec s) :
    Running q w policy dst pc s cs := by
  intro r mem _ valid
  rcases fence_ r fetch edge mem with ⟨src,gate,taken⟩ | ⟨prior,_⟩
  · have head := r.belongs pc (List.mem_range.mpr valid) (src ▸ here.marked)
    cases cells : r.cells <;> rw [cells] at gate
    · obtain ⟨x,y,k,ok⟩ := enabled r gate taken
      exact ⟨s,0,x,y,k,size,ok,head.symm ▸ .enter,by simp [Cells,cells]⟩
    · exact (ordinary _ gate).elim
  · exact old r prior here valid

theorem more (old : Running q w policy loc pc s cs) (here : Attached w loc pc)
    (fetch : w.fetch loc = some b) (edge : dst ∈ b.targets) (simple : regular b)
    (keep : primary b → Iteration.Keeps w.vars cs out)
    (step : RawStep q policy pc s k t) : Running q w policy dst k t out := by
  intro r mem there valid
  rcases fence_ r fetch edge mem with ⟨_,enter,_⟩ | ⟨prior,stay⟩
  · exact (origin simple enter).elim
  · have has := incoming step
    obtain ⟨entry,lap,x,y,n,size,on,path,hold⟩ := old r prior here has
    refine ⟨entry,_,x,y,n,size,on,.edge path (index here.marked prior has) (index there.marked mem valid) step,?_⟩
    intro enabled
    obtain ⟨ms,eq⟩ := Option.isSome_iff_exists.mp enabled
    obtain ⟨ordinary,away⟩ := carries simple (eq ▸ stay)
    have ne : k ≠ r.head := by rw [there.marked] at away; intro e; exact away (congrArg _ e)
    simpa [progress,ne] using (hold enabled).keep (keep ordinary)

theorem batch (old : Running q w policy loc pc s cs) (here : Attached w loc pc)
    (fetch : w.fetch loc = some (.calculation (.batch x))) (edge : dst ∈ (Block.calculation (.batch x)).targets) :
    Running q w policy dst pc s out := by
  intro r mem _ valid
  rcases fence_ r fetch edge mem with ⟨_,bad,_⟩ | ⟨prior,stay⟩
  · cases h : r.cells <;> rw [h] at bad <;> contradiction
  obtain ⟨entry,i,u,v,n,size,on,path,_⟩ := old r prior here valid
  refine ⟨entry,i,u,v,n,size,on,path,?_⟩
  intro enabled
  obtain ⟨ms,eq⟩ := Option.isSome_iff_exists.mp enabled
  rw [eq] at stay
  contradiction

theorem pair (fetch : w.fetch loc = some (.product prod)) (edge : dst ∈ (Block.product prod).targets) :
    Running q w policy dst k t out := by
  intro r mem
  rcases fence_ r fetch edge mem with ⟨_,bad,_⟩ | ⟨_,bad⟩ <;> cases e : r.cells <;> rw [e] at bad <;> contradiction

theorem reached (cur : Running q w policy loc pc s slots) (here : Attached w loc pc) {all : List (Region q w)} (proof : proves all loc pc op)
    (address : Optimizer.Access.ofOp op = some a) (pos : readArg s a.index = .ok idx) :
    ∃ r ∈ all, ∃ entry i x y k, Opened r.spec entry x y k ∧ Path q r.head (indices q r.labels) policy entry i pc s ∧
      ∃ window ∈ r.spec.windows, i < k.toNat ∧ Within window entry i idx.toNat a.width ∧
        idx.toNat + a.width ≤ Optimizer.Elision.extent s a.owner := by
  simp only [proves,address,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at proof
  obtain ⟨r,member,ok⟩ := List.any_eq_true.mp proof.2
  obtain ⟨where_,site⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨entry,i,x,y,k,size,opened,path,_⟩ := cur r (List.contains_iff_mem.mp where_) here proof.1
  exact ⟨r,member,entry,i,x,y,k,opened,path,visited r.audit opened size path site pos⟩

end Running

end ViveProofs.Renderer.Views.Ordinal
