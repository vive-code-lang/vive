-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Formation

/-! Pair the frames from the producer's latest expansions with the
    inferred sparse facts on the published graph. This assignment
    itself solves the entry and successor constraints. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing
open Vacancies (PrincipalFacts)
open Check.Flow (Arrivals FrameOrder Includes)

private def checking (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) : FrameOrder c where
  valid := Formed (env p q.decl plan) q.code facts
  le := Fits (env p q.decl plan)
  refl h := Fits.refl h.width
  trans := Fits.trans
  merge := sent.discipline.merge
  sends valid run := (ok.sending sent links best valid (getElem?_pos q.code _ valid.1) run).forward

theorem FormedBody.closed (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    (∀ pc v, t pc = some v → Formed (env p q.decl plan) q.code facts pc v.live) ∧
      Includes c (Fits (env p q.decl plan)) t := by
  apply sent.recorded.trace.includes (links.bounded sent) (checking ok sent links best)
  intro s init
  obtain ⟨v,here,_⟩ := best.1.entry links.graph.entry
  have aligned := sent.start ok.1.1 init (p:=p) (plan:=plan)
  exact ⟨links.graph.entry,by simp [here],aligned ▸ ok.2.1⟩

/-- Contexts recovered from the actual source worklist and sparse facts. -/
def assignment (facts : Facts) (table : Arrivals) (pc : Nat) :=
  (table pc).map (fun r => view facts pc r.live)

theorem FormedBody.solution (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    Flow.Solution (env p q.decl plan) q.code (assignment facts t) := by
  obtain ⟨valid,seed,initial,done⟩ := ok.closed sent links best
  constructor
  · intro pc _ s mem
    obtain ⟨row,here,rfl⟩ := Option.map_eq_some'.mp (Option.mem_toList.mp mem)
    have h := valid pc row here
    exact ⟨h.width,h.2.2.bound⟩
  · intro bound
    obtain ⟨r,here,fit⟩ := done.entry
    have eq := sent.start ok.1.1 initial (p:=p) (plan:=plan)
    change Fits _ seed r.live at fit
    rw [eq] at fit
    obtain ⟨v,hv,vacancy⟩ := best.1.entry bound
    refine ⟨view facts 0 r.live,by simp [assignment,here],fit,?_⟩
    change (facts 0).join = none ∨ (facts 0).join = none
    rw [hv]; exact vacancy
  intro pc pt ins hit fetch k out next
  obtain ⟨row,here,rfl⟩ := Option.map_eq_some'.mp hit
  have at_ := valid pc row here
  obtain ⟨bounds,v,active,fit⟩ := next_fact best at_.view fetch next
  obtain ⟨xs,sending⟩ := (sent.recorded.checked _ _ here).sends
  obtain ⟨e,mem,rfl,le⟩ := (ok.sending sent links best at_ fetch sending).back _ _ next
  obtain ⟨target,found,weak⟩ := done.send here sending mem
  refine ⟨bounds,view facts e.1 target.live,by simp [assignment,found],le.trans weak,?_⟩
  change (facts e.1).join = none ∨ (facts e.1).join = out.vacancy
  rw [active]; exact fit

theorem FormedBody.agreement (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalAssignment (env p q.decl plan) q.code a) : Agreement c (env p q.decl plan) q.code a :=
  ok.1.agree sent links best fun _ _ _ _ _ _ op => (ok.instruction op).1

theorem FormedBody.principal (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    PrincipalAssignment (env p q.decl plan) q.code (assignment facts t) := by
  have sol := ok.solution sent links best
  obtain ⟨tab,infer,scope⟩ := Flow.solution_iff.mpr ⟨_,sol⟩
  have principal := Flow.principal infer scope
  have rule := ok.agreement sent links principal
  have issued := sent.principal links.graph.entry principal (rule.simulates principal.1 sent.aligned sent.graph)
  have eq : assignment facts t = annotate (Flow.lookup tab) t := by
    funext pc
    unfold assignment annotate
    cases row : t pc
    · cases Flow.lookup tab pc <;> rfl
    have legal := (ok.closed sent links best).1 pc _ row
    have same := best.unique (Vacancies.principal_facts principal) legal.1
    cases slot : Flow.lookup tab pc
    · have absent : facts pc = none := by simpa [Vacancies.project,slot] using same
      simpa [absent] using legal.2.1
    simp [view,same,Vacancies.project,slot]
  rw [eq]
  exact issued

theorem Issued.report (sent : Issued q c t) (best : PrincipalAssignment (env p q.decl plan) q.code (assignment facts t))
    (bound : pc < q.code.size) (hit : assignment facts t pc = some pt) : Recorded (env p q.decl plan) q pc pt := by
  have scope := best.1.scope pc (List.mem_range.mpr bound) pt (by simp [hit])
  obtain ⟨row,here,rfl⟩ := Option.map_eq_some'.mp hit
  exact (sent.masks bound here).recorded (by rw [scope.1]; exact scope.2)

end ViveProofs.Typing.Producer
