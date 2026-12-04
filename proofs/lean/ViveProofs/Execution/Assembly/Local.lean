-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Assembly.Masks
import ViveProofs.Execution.Assembly.Refusal

/-! The concrete one-instruction fallback has the principal frame at its only site, and its declaration permits the immediate refusal. -/
namespace ViveProofs.Execution.Assembly
open Vive.Core Vive.Core.Typing
open ViveProofs.Typing.Producer

open Vive.Analysis
private def code : Array Instr := #[.ret false]
private def point (g : Env) : Point := ⟨entry g,none⟩

private theorem zero {i : Nat} (h : i < code.size) : i = 0 := by
  change i < 1 at h
  omega

private theorem fetch (h : code[pc]? = some ins) : pc = 0 ∧ ins = .ret false := by
  cases zero (Array.getElem?_eq_some_iff.mp h).1
  exact ⟨rfl,(Option.some.inj h).symm⟩

private theorem inferred (g : Env) : Flow.Inferred g code (Flow.start g code) := by
  apply Propagation.Saturates.stable
  intro pc pt ins _ hit k next edge
  cases (fetch hit).2
  cases edge

private theorem start (g : Env) : Flow.lookup (Flow.start g code) 0 = some (point g) := rfl

private theorem scope (h : Flow.Scoped g (point g)) : Flow.Bounded g code (Flow.lookup (Flow.start g code)) := by
  intro pc in_
  cases zero (List.mem_range.mp in_)
  simpa only [start,Option.toList_some,List.mem_singleton,forall_eq] using h

private theorem live (got : (entry g)[i]? = some v) (h : i < g.slots.size) :
    occupied v = (g.slot i).live := by
  rw [at_entry h] at got
  cases Option.some.inj got
  cases (g.slot i).live <;> cases g.roots i <;> rfl

private theorem recorded {q : CheckedProc} (asm : q.decl.isAssembly)
    (header_ : Header q.declineAssembly.decl) (valid : Flow.Scoped (env p q.declineAssembly.decl plan) ⟨entry (env p q.declineAssembly.decl plan),none⟩) :
    Recorded (env p q.declineAssembly.decl plan) q.declineAssembly 0 (point (env p q.declineAssembly.decl plan)) := by
  let g := env p q.declineAssembly.decl plan
  change Recorded g q.declineAssembly 0 (point g)
  obtain ⟨filled,empty,read⟩ := mask_live asm
  have layout : g.slots = q.declineAssembly.decl.args.toArray := header_.layout
  simp only [Recorded,empty,point]
  refine ⟨filled,valid.1,by simp,by simp,?_⟩
  rintro ⟨v,i⟩ mem
  have hit : (entry g)[i]? = some v := by simpa using List.mk_mem_zipIdx_iff_getElem?.mp mem
  have bound : i < g.slots.size := by simpa [entry] using (Array.getElem?_eq_some_iff.mp hit).1
  have chosen : q.declineAssembly.decl.args[i]? = some (g.slot i) := by
    have it := List.mk_mem_zipIdx_iff_getElem?.mp (g.member bound)
    simpa [layout] using it
  have free := header_.free _ (List.mem_of_getElem? chosen)
  refine ⟨?_,(read _ _ chosen).trans (live hit bound).symm,by simp [Env.ty,free]⟩
  rw [show (entry g).size = g.slots.size from valid.1]
  exact valid.2 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit))

theorem recognized {q : CheckedProc} (asm : q.decl.isAssembly) (header_ : Header q.decl)
    (sig : Signature (env p q.declineAssembly.decl plan)) :
    Recognized (env p q.declineAssembly.decl plan) q.declineAssembly := by
  let g := env p q.declineAssembly.decl plan
  have hdr := header_.declined asm
  have eq : q.declineAssembly.code = code := (q.assembly_declined asm).2
  have safe : Flow.Scoped g (point g) := bounded sig rfl
  change Recognized g q.declineAssembly
  refine ⟨Flow.start g code,by rw [eq]; exact inferred g,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · rw [eq]; exact Flow.principal (inferred g) (scope safe)
    · intro pc pt bound_ hit
      cases zero (eq ▸ bound_)
      cases (Option.some.inj ((start g).symm.trans hit))
      exact recorded asm hdr safe
    intro pc bound_ miss
    cases zero (eq ▸ bound_)
    rw [start] at miss
    contradiction
  intro pc pt ins seen hit
  rw [eq] at hit
  obtain ⟨rfl,rfl⟩ := fetch hit
  cases Option.some.inj ((start g).symm.trans seen)
  exact .ret hdr.returns

end ViveProofs.Execution.Assembly
