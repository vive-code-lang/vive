-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Hoisted.Region
import ViveProofs.Renderer.Views.Hoisted.Storage
import ViveProofs.Renderer.Views.Ordinal.Regions

/-! Every incoming edge of the guarded region runs its setter
    or belongs to an earlier visit. A true flag carries the source
    path starting at that preheader, including the captured limits. -/
namespace ViveProofs.Renderer.Views.Hoisted
open Vive.Core Reference Native.ViewC.Hoisted
open Vive.C.Views (Worker Block)
open Vive.C.Views.Control (Attached)
open Native.ViewC.Ordinal (indices primary)
open Renderer.Views.Ordinal (Opened Path)
variable {q : CheckedProc} {w : Worker} {b : Block}

theorem fence_ (r : Region q w) (fetch : w.fetch src = some b) (edge : dst ∈ b.targets) (mem : dst ∈ r.labels) :
    (src = r.entry ∧ b = .mark r.gate) ∨ (src ∈ r.labels ∧ primary b) := by
  obtain ⟨_,_,rows,_⟩ := List.lookup_eq_some_iff.mp fetch
  have out := List.all_eq_true.mp r.closed (src,b) (by rw [rows]; simp)
  have ok := List.all_eq_true.mp out dst edge
  simp only [List.contains_iff_mem.mpr mem,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with rfl | ⟨here,one⟩
  · exact .inl ⟨rfl,Option.some.inj (fetch.symm.trans r.fetch)⟩
  · exact .inr ⟨List.contains_iff_mem.mp here,one⟩

def Armed (r : Region q w) (policy : RunPolicy) (pc : Nat) (s : Slots) :=
  ∃ entry i x y k, q.decl.slots.length ≤ entry.size ∧ Opened r.spec entry x y k ∧
    Path q r.head (indices q r.labels) policy entry i pc s

def Running (q : CheckedProc) (w : Worker) (policy : RunPolicy) (loc : String) (pc : Nat) (s : Slots) (cs : Vive.C.Views.Slots) :=
  ∀ r : Region q w, loc ∈ r.labels → Attached w loc pc → pc < q.code.size →
    ∃ v, Stored w.vars cs r.gate.slot v ∧ (v = true → Armed r policy pc s)

def skips (b : Block) := !(b matches .mark _) && !primary b

namespace Running

theorem absent (fetch : w.fetch loc = some b) (edge : dst ∈ b.targets) (h : skips b) :
    Running q w policy dst k t out := by
  intro r mem
  rcases fence_ r fetch edge mem with ⟨_,rfl⟩ | ⟨_,bad⟩
  · contradiction
  · simp [skips,bad] at h

theorem more (old : Running q w policy loc pc s cs) (here : Attached w loc pc)
    (fetch : w.fetch loc = some b) (edge : dst ∈ b.targets) (simple : Ordinal.regular b)
    (keep : primary b → Iteration.Keeps w.vars cs out)
    (step : RawStep q policy pc s k t) : Running q w policy dst k t out := by
  intro r mem there valid
  rcases fence_ r fetch edge mem with ⟨_,rfl⟩ | ⟨prior,stay⟩
  · contradiction
  have has := Ordinal.incoming step
  obtain ⟨v,val,on⟩ := old r prior here has
  refine ⟨v,val.keep (keep stay),?_⟩
  intro truth
  obtain ⟨entry,i,x,y,n,size,entered,path⟩ := on truth
  exact ⟨entry,_,x,y,n,size,entered,.edge path (Ordinal.index here.marked prior has) (Ordinal.index there.marked mem valid) step⟩

theorem set (fetch : w.fetch loc = some (.mark o)) (here : Attached w loc pc) (size : q.decl.slots.length ≤ s.size)
    (state : Stored w.vars out o.slot bit)
    (on : bit = true → ∀ r : Region q w, o = r.gate → Ordinal.Admitted r.spec s) :
    Running q w policy o.target pc s out := by
  intro r mem _ valid
  rcases fence_ r fetch (.head _) mem with ⟨src,eq⟩ | ⟨_,bad⟩
  · have same := Block.mark.inj eq
    refine ⟨bit,same ▸ state,?_⟩
    intro truth
    obtain ⟨x,y,n,enabled⟩ := on truth r same
    have head := r.belongs pc (List.mem_range.mpr valid) (src ▸ here.marked)
    exact ⟨s,0,x,y,n,size,enabled,head.symm ▸ .enter⟩
  · contradiction

end Running

end ViveProofs.Renderer.Views.Hoisted
