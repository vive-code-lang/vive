-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Formation

/-! Pair the frames from the producer's latest expansions with the
    inferred sparse facts on the published graph. This assignment
    itself solves the entry and successor constraints. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing
open Vacancies (PrincipalFacts)
open Check.Flow (Arrivals FrameOrder Includes)

/-- A frame invariant can follow the real producer when the declared
    transitions and the producer's pairwise joins preserve it. -/
structure Preserved (g : Env) (slots : Array Slot) (code : Array Instr) (valid : Nat → Frame → Prop) : Prop where
  start : valid 0 (entry g)
  merge : ∀ {pc a b u}, a.size = slots.size → valid pc a → valid pc b → Check.joinLive slots a b = .ok u → valid pc (u.getD a)
  step : ∀ {pc pt ins}, pt.frame.size = g.slots.size → valid pc pt.frame → code[pc]? = some ins → Follows g valid pc pt ins

private def checking (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) (holds : Preserved (env p q.decl plan) c.slots q.code valid) :
    FrameOrder c :=
  let g := env p q.decl plan
  let good := fun pc f => Formed g q.code facts pc f ∧ valid pc f
  have order : Discipline g c.slots good := ⟨fun h => h.1.width,by
    intro pc a b u left right join
    obtain ⟨formed,fit⟩ := sent.discipline.merge left.1 right.1 join
    have width := left.1.width.trans (sent.aligned (p:=p) (plan:=plan)).width
    exact ⟨⟨formed,holds.merge width left.2 right.2 join⟩,fit⟩⟩
  { valid := good
    le := Fits g
    refl h := Fits.refl (order.width h)
    trans := Fits.trans
    merge := order.merge
    sends := by
      intro pc row xs here run
      have fetch := getElem?_pos q.code pc here.1.1
      refine (ok.sendingWith sent links best here.1 fetch run _ order ?_).forward
      intro k out edge
      exact ⟨ok.follows best here.1 fetch _ _ edge,holds.step here.1.width here.2 fetch _ _ edge⟩ }

theorem FormedBody.closedWith (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) (holds : Preserved (env p q.decl plan) c.slots q.code valid) :
    (∀ pc v, t pc = some v → Formed (env p q.decl plan) q.code facts pc v.live ∧ valid pc v.live) ∧
      Includes c (Fits (env p q.decl plan)) t := by
  apply sent.recorded.trace.includes (links.bounded sent) (checking ok sent links best holds)
  intro s init
  obtain ⟨v,here,_⟩ := best.1.entry links.graph.entry
  have aligned := sent.start ok.1.1 init (p:=p) (plan:=plan)
  rw [aligned]
  exact ⟨⟨links.graph.entry,by simp [here],ok.2.1⟩,holds.start⟩

theorem FormedBody.closed (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    (∀ pc v, t pc = some v → Formed (env p q.decl plan) q.code facts pc v.live) ∧
      Includes c (Fits (env p q.decl plan)) t := by
  obtain ⟨valid,included⟩ := ok.closedWith sent links best (valid:=fun _ _ => True)
    ⟨trivial,fun _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩
  exact ⟨fun _ _ hit => (valid _ _ hit).1,included⟩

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
