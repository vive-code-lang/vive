-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.FramePlan
import ViveProofs.Typing.Producer.Promises

/-! A demanded, portable preservation claim was available to flow
    checking before SSA allocation and declaration decoration. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Admission

private theorem allocates {o : Origin} (f : o.Frame q b) : Allocation.Allocates b.code q.code := by
  rw [CheckedProc.code,f.graph]
  exact Allocation.built _ _ _ _

private theorem encodes {o : Origin} (f : o.Frame q b) : SSA.Encodes q.graph b.code := by
  rw [f.graph]
  exact SSA.build_encodes _ _ _ _

private theorem unpool_ty (s : Slot) : (unpool s).ty = s.ty := by
  unfold unpool
  split <;> rfl

private theorem sparse_before (d : Proc) : Sparse (beforePromising d) = Sparse d := by
  simp only [Sparse,beforePromising,Proc.slots,List.any_append,List.any_map,Function.comp_def,unpool_ty]

private theorem needs (o : Origin) (b : Body) :
    (o.candidate b).needs = if Sparse (o.candidate b).decl then CallFrame.demands (o.candidate b).code else [] := by
  simp only [Origin.candidate,Body.elaborate,Sparse,Proc.slots,List.any_append]
  rfl

/-- Any portable plan's requested formal, on either exit, belongs
    to the actual original sparse plan of this resolved body. -/
theorem promised {o : Origin} (made : o.Produces source concrete exclude p)
    (unique : (p.procs.map (·.decl.name)).Nodup)
    (decl : signature ∈ o.source.procs) (resolved : resolveBody o.source o.scope o.raw.methods signature = .ok b)
    (frame : o.Frame q (o.candidate b)) (sparse : Sparse q.decl) (proved : Portable p plan)
    (needed : CallFrame.formal k ∈ CallFrame.demands q.code) (present : plan.contains k) :
    (o.batch.plan (o.candidate b)).contains k := by
  have exists_ := congrArg Sparse frame.decl
  simp only [sparse_before] at exists_
  apply made.promise unique decl resolved _ proved.1 present
  · intro key mem q named body issued checked_
    have keeps := proved.2 key mem q (Option.mem_toList.mpr named)
    rw [keeps.checks (encodes issued) (allocates issued) (dst := fun _ => some q.code) rfl rfl]
    exact checked_
  rw [needs,←exists_,if_pos sparse,(allocates frame).demands]
  exact needed

end ViveProofs.Typing.Producer
