-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Assignment

/-! In the formed fragment, successful ordinary compilation supplies
    the principal declarative frame and its exact live and unwind
    masks. This conclusion needs only the static declaration and
    destination checks in FormedBody. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

structure Reports (g : Env) (q : CheckedProc) (a : Flow.AtPC) : Prop where
  principal : PrincipalAssignment g q.code a
  row : ∀ {pc} {point}, pc < q.code.size → a pc = some point → Recorded g q pc point
  blank : ∀ {pc}, pc < q.code.size → a pc = none → q.occupancy[pc]? = some (.narrow 0) ∧ q.unwindAt pc = []

theorem Reports.faithful (h : Reports g q a) (hi : pc < q.code.size) (needs_ : RequiredSite g q.code pc) :
    FaithfulRow g q pc := by
  obtain ⟨point,hit⟩ := Option.isSome_iff_exists.mp (needs_ _ h.principal.1)
  exact (recorded_iff h.principal hi hit).mp (h.row hi hit)

theorem Reports.equivalent (h : Reports g q a) (best : PrincipalAssignment g q.code b) : Reports g q b := by
  refine ⟨best,?_,?_⟩
  · intro pc point hi hit
    apply (recorded_iff best hi hit).mpr
    exact h.faithful hi ((required_site_iff best hi).mpr (by simp [hit]))
  intro pc hi nil
  apply h.blank hi
  cases found : a pc <;> try rfl
  obtain ⟨_,here,_⟩ := h.principal.2 _ best.1 pc hi _ found
  rw [nil] at here
  contradiction

theorem FormedBody.reports (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : Vacancies.PrincipalFacts (env p q.decl plan) q.code facts) :
    Reports (env p q.decl plan) q (assignment facts t) := by
  have actual := ok.principal sent links best
  refine ⟨actual,sent.report actual,?_⟩
  intro pc hi none_
  apply sent.blank hi
  intro path
  obtain ⟨_,here⟩ := Option.isSome_iff_exists.mp ((sent.recorded.active pc).mpr path)
  simp [assignment,here] at none_

/-- The independent flow solver succeeds. At its occupied sites
    the producer masks equal its requirements. At all other sites
    the producer stores a zero bitmap with no disposal. -/
def Inferred (g : Env) (q : CheckedProc) := ∃ t, Flow.Inferred g q.code t ∧ Reports g q (Flow.lookup t)

theorem Reports.inferred (h : Reports g q a) : Inferred g q := by
  obtain ⟨t,infer,scope⟩ := Flow.solution_iff.mpr ⟨a,h.principal.1⟩
  exact ⟨t,infer,h.equivalent (Flow.principal infer scope)⟩

theorem Published.inferred (src : Published p) (mem : q ∈ p.procs) (impl : body q) (form : FormedBody p q plan) :
    Inferred (env p q.decl plan) q := by
  obtain ⟨_,_,sent,links⟩ := src q mem impl
  obtain ⟨facts,best⟩ := principal_facts (env p q.decl plan) links.graph
  have valid : FormedBody p q plan := form
  exact (valid.reports sent links best).inferred

theorem check_inferred (ok : Vive.Core.check input = .ok p) (mem : q ∈ p.procs) (impl : body q)
    (form : FormedBody p q plan) : Inferred (env p q.decl plan) q := (check_published ok).inferred mem impl form

theorem recheck_inferred {img : KeyLower.ConcreteImage} (ok : img.recheck = .ok p) (mem : q ∈ p.procs) (impl : body q)
    (form : FormedBody p q plan) : Inferred (env p q.decl plan) q := (recheck_published ok).inferred mem impl form

theorem files_inferred (ok : Vive.Compiler.fromFiles files configure = .ok p) (mem : q ∈ p.procs) (impl : body q)
    (form : FormedBody p q plan) : Inferred (env p q.decl plan) q := (files_published ok).inferred mem impl form

def FormedProgram (p : Checked) (plan : CallFrame.Plan := {}) := ∀ q ∈ p.procs, body q → FormedBody p q plan

instance : Decidable (FormedProgram p plan) := by unfold FormedProgram; infer_instance

theorem Published.masks (src : Published p) (form : FormedProgram p plan) : MaskFidelity p plan := by
  intro q mem impl pc hi needs_
  obtain ⟨_,_,rows⟩  := src.inferred (plan:=plan) mem impl (form _ mem impl)
  exact rows.faithful hi needs_

theorem check_masks (ok : Vive.Core.check input = .ok p) (form : FormedProgram p plan) : MaskFidelity p plan :=
  (check_published ok).masks form

theorem recheck_masks {img : KeyLower.ConcreteImage} (ok : img.recheck = .ok p) (form : FormedProgram p plan) :
    MaskFidelity p plan := (recheck_published ok).masks form

theorem files_masks (ok : Vive.Compiler.fromFiles files configure = .ok p) (form : FormedProgram p plan) :
    MaskFidelity p plan := (files_published ok).masks form

theorem source_masks (ok : Vive.Compiler.fromSource text = .ok p) (form : FormedProgram p plan) :
    MaskFidelity p plan := (source_published ok).masks form

/-- The successful source walk and the independent solver use the
    same slot frame at each PC, including the order of loan parents. -/
def Synchronized (g : Env) (q : CheckedProc) (rows : Check.Flow.Arrivals) :=
  ∃ tab, Flow.Inferred g q.code tab ∧ Reports g q (Flow.lookup tab) ∧
    ∀ pc, (Flow.lookup tab pc).map Point.frame = (rows pc).map Check.Flow.Payload.live

theorem FormedBody.synchronized (ok : FormedBody p q plan) (issued : Issued q c rows) (links : Links p q c) :
    Synchronized (env p q.decl plan) q rows := by
  obtain ⟨facts,best⟩ := principal_facts (env p q.decl plan) links.graph
  obtain ⟨tab,run,report⟩ := (ok.reports issued links best).inferred
  refine ⟨tab,run,report,fun pc => ?_⟩
  rw [ok.assignment_eq issued links best run]
  unfold assignment
  cases rows pc <;> rfl

theorem Published.frames (src : Published p) (mem : q ∈ p.procs) (impl : body q) (ok : FormedBody p q plan) :
    ∃ c rows, Issued q c rows ∧ Synchronized (env p q.decl plan) q rows := by
  obtain ⟨c,rows,issued,links⟩ := src q mem impl
  exact ⟨c,rows,issued,ok.synchronized issued links⟩

theorem check_frames (src : Vive.Core.check program = .ok p) (mem : q ∈ p.procs) (impl : body q) (ok : FormedBody p q plan) :
    ∃ c rows, Issued q c rows ∧ Synchronized (env p q.decl plan) q rows := (check_published src).frames mem impl ok

theorem files_frames (src : Vive.Compiler.fromFiles files configure = .ok p)
    (mem : q ∈ p.procs) (impl : body q) (ok : FormedBody p q plan) :
    ∃ c rows, Issued q c rows ∧ Synchronized (env p q.decl plan) q rows := (files_published src).frames mem impl ok

end ViveProofs.Typing.Producer
