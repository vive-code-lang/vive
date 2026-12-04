-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ordinal.Region
import ViveProofs.Renderer.Views.Ordinal.Access

/-! A live C label carries a source path from the preheader
    which admitted this copy. The fence check excludes entrances
    that skip the preheader, including a return from a callee. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive.Core Reference Native.ViewC.Ordinal

open Vive.C.Views (Worker Block)
open Vive.C.Views.Control (Attached name)
open Vive.Core.Native.ViewC.Ordinal
variable {q : CheckedProc} {w : Worker} {b : Block}

def Running (q : CheckedProc) (w : Worker) (policy : RunPolicy) (label : String) (pc : Nat) (s : Slots) :=
  ∀ r : Region q w, label ∈ r.labels → Attached w label pc → pc < q.code.size → ∃ entry lap,
    q.decl.slots.length ≤ entry.size ∧ Admitted r.spec entry ∧ Path q r.head (indices q r.labels) policy entry lap pc s

private theorem index (mark : name label = Vive.C.label pc) (mem : label ∈ labels) (valid : pc < q.code.size) :
    pc ∈ indices q labels := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr valid,List.contains_iff_mem.mpr (List.mem_map.mpr ⟨label,mem,mark⟩)⟩

private theorem fence_ (r : Region q w) (fetch : w.fetch src = some b) (edge : dst ∈ b.targets) (mem : dst ∈ r.labels) :
    (src = r.entry ∧ b = .preheader r.gate ∧ dst = r.gate.yes) ∨ (src ∈ r.labels ∧ single b) := by
  obtain ⟨_,_,rows,_⟩ := List.lookup_eq_some_iff.mp fetch
  have out := List.all_eq_true.mp r.closed (src,b) (by rw [rows]; simp)
  have ok := List.all_eq_true.mp out dst edge
  simp only [List.contains_iff_mem.mpr mem,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with ⟨rfl,e⟩ | ⟨here,one⟩
  · exact .inl ⟨rfl,Option.some.inj (fetch.symm.trans r.fetch),e⟩
  · exact .inr ⟨List.contains_iff_mem.mp here,one⟩

def regular (b : Block) := !(b matches .preheader _)

theorem primitive (ok : b.eval vars slots heap = some (.running out)) : regular b := by
  cases b <;> first | rfl | cases ok

namespace Running

theorem begin_ (q : CheckedProc) (w : Worker) (policy : RunPolicy) (s : Slots) : Running q w policy w.entry 0 s :=
  fun r mem => False.elim (r.start mem)

theorem choose (old : Running q w policy loc pc s) (here : Attached w loc pc) (size : q.decl.slots.length ≤ s.size)
    (fetch : w.fetch loc = some b) (edge : dst ∈ b.targets)
    (enabled : ∀ r : Region q w, b = .preheader r.gate → dst = r.gate.yes → Admitted r.spec s) :
    Running q w policy dst pc s := by
  intro r mem _ valid
  rcases fence_ r fetch edge mem with ⟨src,gate,taken⟩ | ⟨prior,_⟩
  · have head := r.belongs pc (List.mem_range.mpr valid) (src ▸ here.marked)
    exact ⟨s,0,size,enabled r gate taken,head.symm ▸ .enter⟩
  · exact old r prior here valid

theorem more (old : Running q w policy loc pc s) (here : Attached w loc pc)
    (fetch : w.fetch loc = some b) (edge : dst ∈ b.targets) (simple : regular b)
    (step : RawStep q policy pc s k t) : Running q w policy dst k t := by
  intro r mem there valid
  rcases fence_ r fetch edge mem with ⟨_,rfl,_⟩ | ⟨prior,_⟩
  · contradiction
  · have has : pc < q.code.size := by
      cases step <;> exact (Array.getElem?_eq_some_iff.mp (by assumption)).1
    obtain ⟨entry,lap,size,on,path⟩ := old r prior here has
    exact ⟨entry,_,size,on,.edge path (index here.marked prior has) (index there.marked mem valid) step⟩

theorem pair (fetch : w.fetch loc = some (.product prod)) (edge : dst ∈ (Block.product prod).targets) :
    Running q w policy dst k t := by
  intro r mem
  rcases fence_ r fetch edge mem with ⟨_,bad,_⟩ | ⟨_,bad⟩ <;> contradiction

theorem reached (cur : Running q w policy loc pc s) (here : Attached w loc pc) {all : List (Region q w)} (proof : proves all loc pc op)
    (address : Optimizer.Access.ofOp op = some a) (pos : readArg s a.index = .ok idx) :
    ∃ r ∈ all, ∃ entry i x y k, Opened r.spec entry x y k ∧ Path q r.head (indices q r.labels) policy entry i pc s ∧
      ∃ window ∈ r.spec.windows, i < k.toNat ∧ (idx.toNat : Int) = number window.position entry i ∧
        idx.toNat + a.width ≤ Optimizer.Elision.extent s a.owner := by
  simp only [proves,address,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at proof
  obtain ⟨r,member,ok⟩ := List.any_eq_true.mp proof.2
  obtain ⟨where_,site⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨entry,i,size,⟨x,y,k,opened⟩,path⟩ := cur r (List.contains_iff_mem.mp where_) here proof.1
  exact ⟨r,member,entry,i,x,y,k,opened,path,visited r.audit opened size path site pos⟩

end Running

end ViveProofs.Renderer.Views.Ordinal
