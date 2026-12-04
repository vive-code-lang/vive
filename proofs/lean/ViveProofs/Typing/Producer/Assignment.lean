-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Solver

/-! Pair the frames from the producer's latest expansions with the
    inferred sparse facts on the published graph. This assignment
    itself solves the entry and successor constraints. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing
open Vacancies (PrincipalFacts)
open Check.Flow (Arrivals FrameOrder Includes)

def StableMerge (slots : Array Slot) (valid : Nat → Frame → Prop) :=
  ∀ {pc a b u}, Check.MergeableFrame slots a → Check.MergeableFrame slots b →
    valid pc a → valid pc b → Check.joinLive slots a b = .ok u → valid pc (u.getD a)

/-- A frame invariant can follow the real producer when the declared
    transitions and the producer's pairwise joins preserve it. -/
structure Preserved (g : Env) (slots : Array Slot) (code : Array Instr) (facts : Facts) (valid : Nat → Frame → Prop) : Prop where
  start : valid 0 (entry g)
  merge : StableMerge slots valid
  step : ∀ {pc pt ins}, pt.frame.size = g.slots.size → facts pc = some pt.vacancy →
    valid pc pt.frame → code[pc]? = some ins → Follows g valid pc pt ins

theorem Issued.disciplineWith (sent : Issued q c t)
    (base : Discipline (env p q.decl plan) c.slots (Formed (env p q.decl plan) q.code facts) rel)
    (stable : StableMerge c.slots valid) :
    Discipline (env p q.decl plan) c.slots (fun pc f => Formed (env p q.decl plan) q.code facts pc f ∧ valid pc f) rel := by
  refine ⟨base.refl,fun h => h.1.width,?_⟩
  intro pc a b u left right join
  obtain ⟨formed,fit⟩ := base.merge left.1 right.1 join
  have l := sent.form_iff.mp left.1.legal
  have r := sent.form_iff.mp right.1.legal
  exact ⟨⟨formed,stable l r left.2 right.2 join⟩,fit⟩

private def checking (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) (holds : Preserved (env p q.decl plan) c.slots q.code facts valid)
    (base : Discipline (env p q.decl plan) c.slots (Formed (env p q.decl plan) q.code facts) rel)
    (trans : ∀ {a b x}, rel a b → rel b x → rel a x) :
    FrameOrder c :=
  let g := env p q.decl plan
  let good := fun pc f => Formed g q.code facts pc f ∧ valid pc f
  have order := sent.disciplineWith (valid:=valid) base holds.merge
  { valid := good
    le := rel
    refl h := order.refl (order.width h)
    trans := trans
    merge := order.merge
    sends := by
      intro pc row xs here run
      have fetch := getElem?_pos q.code pc here.1.1
      refine (ok.sendingWith sent links best here.1 fetch run _ order ?_).forward
      intro k out edge
      exact ⟨ok.follows sent links best here.1 fetch _ _ edge,holds.step here.1.width here.1.view here.2 fetch _ _ edge⟩ }

theorem FormedBody.closedUnder (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) (holds : Preserved (env p q.decl plan) c.slots q.code facts valid)
    (base : Discipline (env p q.decl plan) c.slots (Formed (env p q.decl plan) q.code facts) rel)
    (trans : ∀ {a b x}, rel a b → rel b x → rel a x) :
    (∀ pc v, t pc = some v → Formed (env p q.decl plan) q.code facts pc v.live ∧ valid pc v.live) ∧
      Includes c rel t := by
  apply sent.recorded.trace.includes (links.bounded sent) (checking ok sent links best holds base trans)
  intro s init
  obtain ⟨v,here,_⟩ := best.1.entry links.graph.entry
  have aligned := sent.start links.origins init (p:=p) (plan:=plan)
  rw [aligned]
  exact ⟨⟨links.graph.entry,by simp [here],links.initial,.start⟩,holds.start⟩

theorem FormedBody.closedWith (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) (holds : Preserved (env p q.decl plan) c.slots q.code facts valid) :
    (∀ pc v, t pc = some v → Formed (env p q.decl plan) q.code facts pc v.live ∧ valid pc v.live) ∧
      Includes c (Fits (env p q.decl plan)) t :=
  ok.closedUnder sent links best holds sent.discipline Fits.trans

theorem Preserved.all (g : Env) (slots code facts) : Preserved g slots code facts (fun _ _ => True) :=
  ⟨trivial,fun _ _ _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩

theorem FormedBody.closed (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    (∀ pc v, t pc = some v → Formed (env p q.decl plan) q.code facts pc v.live) ∧
      Includes c (Fits (env p q.decl plan)) t := by
  obtain ⟨valid,included⟩ := ok.closedWith sent links best (Preserved.all _ _ _ _)
  exact ⟨fun _ _ hit => (valid _ _ hit).1,included⟩

/-- Contexts recovered from the actual source worklist and sparse facts. -/
def assignment (facts : Facts) (table : Arrivals) (pc : Nat) :=
  (table pc).map (fun r => view facts pc r.live)

theorem FormedBody.ordered (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    Order.Solution (env p q.decl plan) q.code (assignment facts t) := by
  let g := env p q.decl plan
  have order := Order.discipline (p:=p) (plan:=plan) (facts:=facts) sent
  obtain ⟨valid,seed,initial,done⟩ := ok.closedUnder sent links best (Preserved.all _ _ _ _) order (Check.frames g.slots).trans
  constructor
  · intro pc _ s mem
    obtain ⟨row,here,rfl⟩ := Option.map_eq_some'.mp (Option.mem_toList.mp mem)
    have h := (valid pc row here).1
    exact ⟨h.width,h.legal.bound⟩
  · intro hi
    obtain ⟨r,here,fit⟩ := done.entry
    have eq := sent.start links.origins initial (p:=p) (plan:=plan)
    change Order.LE _ seed r.live at fit
    rw [eq] at fit
    obtain ⟨v,hv,empty⟩ := best.1.entry hi
    refine ⟨view facts 0 r.live,by simp [assignment,here],fit,?_⟩
    left
    simp only [view,hv]
    rcases empty with h|h <;> exact h
  intro pc pt ins hit fetch k out next
  obtain ⟨row,here,rfl⟩ := Option.map_eq_some'.mp hit
  have at_ := (valid _ _ here).1
  obtain ⟨bound,v,active,fit⟩ := next_fact best at_.view fetch next
  obtain ⟨xs,send⟩ := (sent.recorded.checked _ _ here).sends
  have trace := ok.sendingWith sent links best at_ fetch send _ order (ok.follows sent links best at_ fetch)
  obtain ⟨e,mem,rfl,le⟩ := trace.back _ _ next
  obtain ⟨target,found,weak⟩ := done.send here send mem
  refine ⟨bound,view facts e.1 target.live,by simp [assignment,found],(Check.frames g.slots).trans le weak,?_⟩
  change (facts e.1).join = none ∨ out.vacancy = (facts e.1).join
  rw [active]
  exact fit.imp_right Eq.symm

theorem FormedBody.solution (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    Flow.Solution (env p q.decl plan) q.code (assignment facts t) :=
  (ok.ordered sent links best).solution

theorem FormedBody.windows (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    WindowsReady (env p q.decl plan) q.code (assignment facts t) := by
  intro pc pt op y n hit fetch
  obtain ⟨row,found,rfl⟩ := Option.map_eq_some'.mp hit
  exact ok.ready ((ok.closed sent links best).1 pc row found) fetch

theorem FormedBody.principal_windows (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalAssignment (env p q.decl plan) q.code a) : WindowsReady (env p q.decl plan) q.code a := by
  intro pc pt op y n hit fetch
  have facts := Vacancies.principal_facts best
  obtain ⟨v,found,fit⟩ := best.2 _ (ok.solution sent links facts) pc (Array.getElem?_eq_some_iff.mp fetch).1 pt hit
  exact (ok.windows sent links facts found fetch).narrow fit.1

theorem FormedBody.agreement (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalAssignment (env p q.decl plan) q.code a) : Agreement c (env p q.decl plan) q.code a :=
  ok.1.agreeWith sent links best (ok.principal_windows sent links best) fun _ _ _ _ _ _ op => ⟨links.applicable sent op,ok.aggregate sent links op⟩

private theorem agreed (best : PrincipalFacts g code facts) (upper : PrincipalAssignment g code labels)
    (hi : pc < code.size) (at_ : labels pc = some v) : facts pc = some v.vacancy := by
  simpa [Vacancies.project,at_] using best.unique (Vacancies.principal_facts upper) hi

private def beneath (g : Env) (labels : Flow.AtPC) (pc : Nat) (frame : Frame) :=
  ∃ v, labels pc = some v ∧ Order.LE g frame v.frame

private theorem bounded (valid : WindowsReady (env p q.decl plan) q.code labels) (sent : Issued q c t) (entry_ : 0 < q.code.size)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) (upper : PrincipalAssignment (env p q.decl plan) q.code labels)
    (solution : Order.Solution (env p q.decl plan) q.code labels) :
    Preserved (env p q.decl plan) c.slots q.code facts (beneath (env p q.decl plan) labels) := by
  let g := env p q.decl plan
  constructor
  · obtain ⟨v,hit,le,_⟩ := solution.entry entry_
    exact ⟨v,hit,le⟩
  · intro pc a b x left right l r merged
    obtain ⟨v,found,lo⟩ := l
    obtain ⟨w,seen,hi⟩ := r
    cases Option.some.inj (seen.symm.trans found)
    refine ⟨_,found,?_⟩
    rw [Order.aligned sent.aligned] at lo hi ⊢
    exact (Check.joinLive_principal left right merged).2.2 _ lo hi
  intro pc pt ins width fact old fetch k out next
  have hi := (Array.getElem?_eq_some_iff.mp fetch).1
  obtain ⟨v,here,lt⟩ := old
  have vacancy := Option.some.inj (fact.symm.trans (agreed best upper hi here))
  have le : Typing.Context.Below g pt v := ⟨lt,.inr vacancy⟩
  obtain ⟨u,edge,new_⟩ := Order.next valid here fetch le ((Typing.Context.width le) ▸ width) next
  obtain ⟨_,w,active,more⟩ := solution.next _ _ _ here fetch _ _ edge
  exact ⟨w,active,((Typing.Context.domain g).trans new_ more).1⟩

private theorem earlier (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) (upper : PrincipalAssignment (env p q.decl plan) q.code labels)
    (solution : Order.Solution (env p q.decl plan) q.code labels) :
    Order.Finer (env p q.decl plan) q.code (assignment facts t) labels := by
  have compare := bounded (ok.principal_windows sent links upper) sent links.graph.entry best upper solution
  have covered := (ok.closedWith sent links best compare).1
  intro pc hi where_ hit
  obtain ⟨row,at_,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨_,v,got,less⟩ := covered _ _ at_
  exact ⟨v,got,less,.inr (by simp [view,agreed best upper hi got])⟩

/-- The actual issuer and independent inference choose precisely the
    same state at every instruction in the published body. -/
theorem FormedBody.table_exact (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) (inferred : Flow.Inferred (env p q.decl plan) q.code tab)
    (hi : pc < q.code.size) : Flow.lookup tab pc = assignment facts t pc := by
  obtain ⟨_,path,scope⟩ := Flow.solution_iff.mpr ⟨_,ok.solution sent links best⟩
  rw [←inferred.unique path] at scope
  exact Order.same (Order.least (ok.windows sent links best) (ok.ordered sent links best) inferred)
    (earlier ok sent links best (Flow.principal inferred scope) (Order.inferred_solution inferred scope)) hi

theorem FormedBody.assignment_eq (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) (inferred : Flow.Inferred (env p q.decl plan) q.code tab) :
    Flow.lookup tab = assignment facts t := by
  funext pc
  by_cases hi : pc < q.code.size
  · exact ok.table_exact sent links best inferred hi
  have width := ((Vive.Analysis.Domain.arrays_iff _).mp inferred.closed.1).1
  have len : q.code.size = tab.size := by simpa [Vive.Analysis.Propagation.start] using width
  have old : t pc = none := by
    cases h : t pc
    · rfl
    exact (hi ((ok.closed sent links best).1 _ _ h).1).elim
  simp [Flow.lookup,assignment,old,getElem?_neg tab pc (len ▸ hi)]

theorem FormedBody.principal (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) :
    PrincipalAssignment (env p q.decl plan) q.code (assignment facts t) := by
  obtain ⟨_,inferred,scope⟩ := Flow.solution_iff.mpr ⟨_,ok.solution sent links best⟩
  rw [←ok.assignment_eq sent links best inferred]
  exact Flow.principal inferred scope

theorem Issued.report (sent : Issued q c t) (best : PrincipalAssignment (env p q.decl plan) q.code (assignment facts t))
    (bound : pc < q.code.size) (hit : assignment facts t pc = some pt) : Recorded (env p q.decl plan) q pc pt := by
  have scope := best.1.scope pc (List.mem_range.mpr bound) pt (by simp [hit])
  obtain ⟨row,here,rfl⟩ := Option.map_eq_some'.mp hit
  exact (sent.masks bound here).recorded (by rw [scope.1]; exact scope.2)

end ViveProofs.Typing.Producer
