-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Instructions
import ViveProofs.Typing.Refinement

/-! Transfer local judgments to canonical inference. For a general
    unrooted solution refinement suffices. For an issued body, the
    inferred table equals its producer assignment exactly. -/
namespace ViveProofs.Typing
open Vive.Core Vive.Core.Typing

theorem PathReturns.complete (no : Plain.Unbound g) (h : PathReturns g f ok) : Returns g f ok := by
  unfold PathReturns at h
  unfold Returns
  unfold Plain.Unbound at no
  simpa [no] using h

theorem PathFormal.complete (no : Plain.Unbound g) (h : PathFormal g f q args i s) : Formal g f q args i s := by
  unfold PathFormal at h
  unfold Formal
  simpa [From,PathFrom,no i] using h

theorem PathObligations.complete (no : Plain.Unbound g) (h : PathObligations g f op) : Obligations g f op := by
  unfold PathObligations at h
  split at h
  · obtain ⟨q,found,all⟩ := h
    exact ⟨q,found,fun p mem => (all p mem).complete no⟩
  all_goals try exact h
  all_goals
    refine ⟨?_,h.2⟩
    simp [Product,no _]

theorem PathReads.complete (no : Plain.Unbound g) (h : PathReads g f op) : Reads g f op := by
  refine ⟨h.words,?_,h.separate,h.obligations.complete no⟩
  intro pair mem
  refine ⟨h.access pair mem,fun write src held => ⟨?_,?_⟩⟩
  · unfold From
    rw [no]
    simp
  intro exclusive
  exact h.exclusive _ _ fun _ reads => ((reads.2.1 pair mem).2 write src held).2 exclusive

private theorem unbound_retirable (no : Plain.Unbound g) : Retirable g f op := by
  right
  have empty : returnedWindows g = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i mem
    obtain ⟨_,yes⟩ := List.mem_filter.mp mem
    have named := no i
    unfold Env.roots origins at named
    cases absent : (g.slot i).origins <;> simp [absent] at named yes
  simp [empty,WindowOrigins.Productive,WindowOrigins.retained?,Id.run]

theorem PathLocal.complete (no : Plain.Unbound g) (h : PathLocal g s ins) : Local g s ins := by
  cases h with
  | jump => exact .jump
  | fault => exact .fault
  | ret post => exact .ret (post.complete no)
  | step types reads => exact .step types (reads.complete no) (unbound_retirable no)

namespace Producer

def Recognized (g : Env) (q : CheckedProc) :=
  ∃ t, Flow.Inferred g q.code t ∧ Reports g q (Flow.lookup t) ∧ LocalAt g q (Flow.lookup t)

theorem LocallyTyped.recognized (no : Plain.Unbound g) (typed : LocallyTyped g q) : Recognized g q := by
  obtain ⟨a,best,sites⟩ := typed
  obtain ⟨t,inferred,report⟩ := best.inferred
  refine ⟨t,inferred,report,?_⟩
  intro pc s ins hit fetch
  obtain ⟨v,here,fit⟩ := report.principal.2 _ best.principal.1 pc (Array.getElem?_eq_some_iff.mp fetch).1 _ hit
  exact (path_local_of_weaker fit (sites pc v ins here fetch)).complete no

theorem Recognized.locallyTyped (valid : Recognized g q) : LocallyTyped g q := by
  obtain ⟨_,_,reports,sites⟩ := valid
  exact ⟨_,reports,sites⟩

theorem Published.recognized (src : Published p) (mem : q ∈ p.procs) (impl : body q)
    (syntax_ : Inspectable p q plan) : Recognized (env p q.decl plan) q := by
  obtain ⟨_,_,sent,links⟩ := src q mem impl
  obtain ⟨facts,best⟩ := principal_facts (env p q.decl plan) links.graph
  obtain ⟨tab,inferred,reports⟩ := (syntax_.formed.reports sent links best).inferred
  refine ⟨tab,inferred,reports,?_⟩
  rw [syntax_.formed.assignment_eq sent links best inferred]
  exact syntax_.checked sent links best

def Bodies (p : Checked) (plan : CallFrame.Plan) :=
  ∀ q ∈ p.procs, body q → Recognized (env p q.decl plan) q

theorem Bodies.contexts (all : Bodies p plan) : ∃ frames, Contexts p plan p.procs frames := by
  have setup : ∀ qs : List CheckedProc, qs ⊆ p.procs → ∃ frames, Contexts p plan qs frames := by
    intro qs
    induction qs with
    | nil => exact fun _ => ⟨_,.nil⟩
    | cons q qs ih =>
      intro more
      obtain ⟨m,rest⟩ := ih (fun _ mem => more (List.mem_cons_of_mem _ mem))
      by_cases impl : body q
      · obtain ⟨_,hit,_⟩ := all _ (more List.mem_cons_self) impl
        exact ⟨_,.worker impl hit rest⟩
      exact ⟨_,.external (Bool.eq_false_iff.mpr impl) rest⟩
  exact setup p.procs (by simp)

theorem Bodies.installed (all : Bodies p plan) (h : Contexts p plan p.procs m)
    (distinct : (p.procs.map (·.decl.name)).Nodup) (mem : q ∈ p.procs) (impl : body q) :
    ∃ t, m[q.decl.name]? = some t ∧ Reports (env p q.decl plan) q (Flow.lookup t) ∧
      LocalAt (env p q.decl plan) q (Flow.lookup t) := by
  obtain ⟨t,got,ok⟩ := h.procedure distinct mem impl
  obtain ⟨other,run,info⟩ := all _ mem impl
  cases Vive.Analysis.Propagation.Saturates.unique ok run
  exact ⟨_,got,info⟩

end Producer
end ViveProofs.Typing
