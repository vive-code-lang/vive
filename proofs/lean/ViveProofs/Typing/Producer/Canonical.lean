-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Instructions
import ViveProofs.Typing.Refinement

/-! Transfer local judgments to canonical inference. For a general
    unrooted solution the two principal assignments refine each other. For an issued body, the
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
  exact h.lending _ fun _ reads => ((reads.2.1 pair mem).2 write src held).2 exclusive

/-- Mutually refining frames have the same loan paths even if the
    possible parents of an alternative appear in different orders. -/
private theorem covers_same (ab : Fits g a b) (ba : Fits g b a) (roots : xs ⊆ ys)
    (old : CoveredBy via b xs i) : CoveredBy via a ys i := by
  have step {i : Nat} {state : SlotState} (shape : state matches .borrowed .. | .alternatives ..)
      (at_ : b[i]? = some state) (ok : via i)
      (more : ∀ k ∈ state.parents, CoveredBy via a ys k) : CoveredBy via a ys i := by
    have inside : i < a.size := by
      rw [ab.1,←ab.2.1]
      exact (Array.getElem?_eq_some_iff.mp at_).1
    have prior := getElem?_pos a i inside
    have back := ba.get i
    have sub := States.parents (ab.get i)
    simp only [prior,at_,Option.getD_some] at back sub
    have parent : state.parents ≠ [] := by
      cases state <;> try contradiction
      rename_i loan
      cases loan <;> simp [SlotState.parents,LoanOrigin.roots]
    have either : a[i] matches .borrowed .. | .alternatives .. := by
      rcases back with eq | ⟨_,_,err⟩ | ⟨_,_,plain,wider⟩
      · rwa [←eq]
      · contradiction
      cases here : a[i] <;> rw [here] at plain wider <;> try contradiction
      · rename_i loan
        cases loan <;> first | rfl | contradiction
      · exact (parent (List.subset_nil.mp wider)).elim
    cases eq : a[i] <;> rw [eq] at either sub prior <;> try contradiction
    rename_i loan
    cases loan with
    | exact j field => exact .projection ok prior (more j (sub (by simp [SlotState.parents,LoanOrigin.roots])))
    | alternatives j k js => exact .choices ok prior (fun p hit => more p (sub hit))
    | product => contradiction
  induction old with
  | named mem => exact .named (roots mem)
  | projection ok at_ _ ih => exact step rfl at_ ok (by simpa [SlotState.parents,LoanOrigin.roots] using ih)
  | choices ok at_ _ ih => exact step rfl at_ ok ih

private theorem same_retirable (no : Plain.Unbound g) (ab : Fits g a b) (ba : Fits g b a)
    (old : Retirable g b op) : Retirable g a op := by
  right
  have none_ (i) : (g.slot i).origins = none := by
    have bare := no i
    unfold Env.roots origins at bare
    cases hit : (g.slot i).origins <;> simp [hit] at bare ⊢
  refine ⟨?_,?_⟩
  · intro i mem on
    have oldOn := active_of_fits ab on
    have ok := old.relocatable i mem oldOn
    have nonempty : WindowOrigins.sources a (endingSlots op) i ≠ [] := by
      obtain ⟨j,hit⟩ := List.exists_mem_of_ne_nil _ (old.productive i mem oldOn)
      exact List.ne_nil_of_mem (ba.widens.sources hit)
    unfold WindowOrigins.checkedSources at ok ⊢
    dsimp only at ok ⊢
    split at ok <;> try contradiction
    rename_i good
    split <;> try assumption
    rename_i bad
    exfalso
    apply bad
    rcases Bool.or_eq_true_iff.mp good with keep | all
    · exact Bool.or_eq_true_iff.mpr (.inl keep)
    apply Bool.or_eq_true_iff.mpr
    right
    obtain ⟨group,all⟩ := Bool.and_eq_true_iff.mp all
    refine Bool.and_eq_true_iff.mpr ⟨group,?_⟩
    apply List.all_eq_true.mpr
    intro k edge
    have path := CoveredBy.accepts_sound (List.all_eq_true.mp all k ((States.parents (ab.get i)) edge))
    exact CoveredBy.check_iff.mpr (covers_same ab ba (fun _ hit => ba.widens.sources hit) path)
  simp [WindowOrigins.retained?,WindowOrigins.lenders,none_,Id.run]

private theorem local_same (no : Plain.Unbound g) (ab : Weaker g a b) (ba : Weaker g b a)
    (h : Local g b ins) : Local g a ins := by
  cases h with
  | jump => exact .jump
  | fault => exact .fault
  | ret post => exact .ret ((path_returns_of_fits ab.1 post).complete no)
  | step types reads release =>
    exact .step types ((path_reads_of_fits (ab.1.retired _) types reads).complete no)
      (same_retirable no ab.1 ba.1 release)

namespace Producer

def Recognized (g : Env) (q : CheckedProc) :=
  ∃ t, Flow.Inferred g q.code t ∧ Reports g q (Flow.lookup t) ∧ LocalAt g q (Flow.lookup t)

theorem LocallyTyped.recognized (no : Plain.Unbound g) (typed : LocallyTyped g q) : Recognized g q := by
  obtain ⟨a,best,sites⟩ := typed
  obtain ⟨t,inferred,report⟩ := best.inferred
  refine ⟨t,inferred,report,?_⟩
  intro pc s ins hit fetch
  obtain ⟨v,here,fit⟩ := report.principal.2 _ best.principal.1 pc (Array.getElem?_eq_some_iff.mp fetch).1 _ hit
  obtain ⟨s',same,back⟩ := best.principal.2 _ report.principal.1 pc (Array.getElem?_eq_some_iff.mp fetch).1 _ here
  cases Option.some.inj (same.symm.trans hit)
  exact local_same no fit back (sites pc v ins here fetch)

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
