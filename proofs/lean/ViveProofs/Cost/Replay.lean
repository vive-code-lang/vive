-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Admission
import ViveProofs.Typing.Vacancies

/-! Replay of an issued graph uses its preservation plan and indexed
    call policy. A principal typing covers every site the visitor can
    enqueue, including both destinations of a feasible refusal. -/
namespace ViveProofs.Cost.Admission

open Vive.Core Vive.Core.Typing
open Check.Flow (setup enabled Summary)

variable {α : Type}

private theorem issued (typed : Implicit p root plan n) (bindings : (p.methods.map Prod.fst).Nodup)
    (mem : q ∈ p.procs) (impl : body q) :
    Covered (setup source q.decl q.code q.decl.slots.toArray p.withoutErr plan materialize)
      (fun i => i < q.code.size ∧ ∃ x, n.point q.decl.name i = some x) := by
  have h := (typed.typed.atProc q mem).2
  simp only [impl,if_true,typed.fixed] at h
  obtain ⟨nonempty,⟨x,found,_⟩,checked⟩ := h
  refine ⟨⟨nonempty,x,found⟩,fun _ atPC => atPC.1,?_⟩
  rintro i ⟨bound,s,hit⟩ j dst
  let c := setup source q.decl q.code q.decl.slots.toArray p.withoutErr plan materialize
  change j ∈ enabled c i q.code[i]! at dst
  obtain ⟨_,ins,fetch,_,_,next⟩ := checked i bound s hit
  rw [getElem!_pos q.code i bound,(Array.getElem?_eq_some_iff.mp fetch).2] at dst
  have follow (k) (t) (step : Next (env p q.decl plan) i s ins k t) :
      k < q.code.size ∧ ∃ x, n.point q.decl.name k = some x := by
    obtain ⟨range,x,here,_⟩ := next k t step
    exact ⟨range,x,here⟩
  cases ins with
  | fault | ret => simp [enabled] at dst
  | jump k =>
    obtain rfl := List.mem_singleton.mp dst
    exact follow _ _ .jump
  | step op yes no =>
    have allow := ViveProofs.Typing.Vacancies.replayed_refusal (op := op) typed bindings mem impl bound hit
    change c.possible i op = _ at allow
    by_cases refusal : c.possible i op
    · simp [enabled,refusal] at dst
      rcases dst with rfl | rfl
      · exact follow _ _ (.refusal (allow ▸ refusal))
      · exact follow _ _ .success
    simp [enabled,refusal] at dst
    subst j
    exact follow _ _ .success

/-- The compiler's successful typing supplies the graph invariant for
    its ordinary admission replay. Distinct method binding groups
    connect the indexed and declarative call policies. -/
theorem certified (ok : certify p root = .ok proof) (bindings : (p.methods.map Prod.fst).Nodup)
    (mem : q ∈ p.procs) (impl : body q) (summary : Summary α) (materialize : Bool) :
    Accounted source q.decl q.code p.withoutErr (CallFrame.infer p) summary materialize :=
  walked _ _ _ _ _ _ _ (issued (certifyWith_sound ok) bindings mem impl)

end ViveProofs.Cost.Admission
