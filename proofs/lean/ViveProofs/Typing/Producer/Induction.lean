-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Scopes

/-! Induction on frames visited by the ordinary producer. The step
    rule can use the local operand and availability checks performed
    on the raw instruction before SSA coalescing. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Vacancies (PrincipalFacts)
open Check.Flow (Config Inspection Confirmed IssueInvariant)

/-- The real source transfer at a visited instruction. The read map
    can change value operands and preserves storage locations. -/
def InspectedAt (g : Env) (c : Config) (pc : Nat) (pt : Point) : Instr → Prop
  | .step op y n => ∃ (raw : Op) (r : ReadMap), c.code[pc]? = some (.step raw y n) ∧ r.operation raw = op ∧
      Check.Flow.Retirement.Ready g pt.frame op ∧
      let before := retire g pt.frame op
      Inspection c pc before raw ∧ Check.transfer c.scope pc (SlotState.hasLoan before) before raw =
        .ok ((advance g pt op true).frame,(advance g pt op false).frame)
  | _ => True

theorem FormedBody.inspectedAt (ok : FormedBody p q plan) (made : Issued q c t) (links : Links p q c)
    (formed : Formed (env p q.decl plan) q.code facts pc row.live) (visit : Confirmed c pc row)
    (fetch : q.code[pc]? = some ins) : InspectedAt (env p q.decl plan) c pc (view facts pc row.live) ins := by
  cases ins <;> try trivial
  rename_i op y n
  obtain ⟨r,match_⟩ := made.graph pc
  obtain ⟨raw,located,eq⟩ := Option.map_eq_some'.mp (match_.symm.trans fetch)
  cases raw <;> try contradiction
  rename_i source next fail_
  obtain ⟨rfl,rfl,rfl⟩ := IR.Instruction.step.inj eq
  have cfg := made.recorded.trace.configured
  have ready := ok.ready formed fetch
  have observed := Check.Flow.Retirement.observed visit located
  have promoted := made.retired (p:=p) (plan:=plan) (r:=r) observed
  have checked := visit.inspection cfg located
  rw [promoted] at checked
  refine ⟨source,r,located,rfl,ready,checked,?_⟩
  obtain ⟨⟨a,b⟩,ran⟩ := checked.accepted
  rw [legal_holders cfg (made.form_iff.mp (ready.formed formed.legal))] at ran
  have action := links.action made r located fetch (ok.aggregate made links fetch)
    (view facts pc row.live) row observed formed.width (a:=a) (b:=b) (held:=SlotState.hasLoan (retire (env p q.decl plan) row.live (r.operation source)))
  rw [promoted] at action
  obtain ⟨yes,no⟩ := action ran
  rw [yes,no] at ran
  exact ran

structure Maintained (g : Env) (c : Config) (code : Array Instr) (facts : Facts) (valid : Nat → Frame → Prop) : Prop where
  start : valid 0 (entry g)
  merge : StableMerge c.slots valid
  step : ∀ {pc pt ins}, Check.MergeableFrame g.slots pt.frame → facts pc = some pt.vacancy →
    valid pc pt.frame → code[pc]? = some ins → InspectedAt g c pc pt ins → Follows g valid pc pt ins

/-- The incoming frame at every visited PC satisfies an invariant
    preserved by accepted transfers and joins of formed inputs. -/
theorem FormedBody.maintains (ok : FormedBody p q plan) (made : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) (rule : Maintained (env p q.decl plan) c q.code facts valid)
    (hit : t pc = some row) : valid pc row.live := by
  let g := env p q.decl plan
  let good := fun pc f => Formed g q.code facts pc f ∧ valid pc f
  have base := made.discipline (p:=p) (plan:=plan) (facts:=facts)
  have order := made.disciplineWith (valid:=valid) base rule.merge
  have holds : IssueInvariant c good := by
    constructor
    · exact fun left right joint => (order.merge left right joint).1
    intro pc row xs here carried sent
    have fetch := getElem?_pos q.code pc here.1.1
    have inspect := ok.inspectedAt made links here.1 ⟨carried,xs,sent⟩ fetch
    refine (ok.sendingWith made links best here.1 fetch sent _ order ?_).forward
    intro k next edge
    exact ⟨ok.follows made links best here.1 fetch _ _ edge,rule.step here.1.legal here.1.view here.2 fetch inspect _ _ edge⟩
  have start : ∀ s, c.slots.mapM (Check.entrySlot c.scope.decl) = .ok s → good 0 s := by
    intro s init
    obtain ⟨v,here,_⟩ := best.1.entry links.graph.entry
    rw [made.start links.origins init (p:=p) (plan:=plan)]
    exact ⟨⟨links.graph.entry,by simp [here],links.initial,.start⟩,rule.start⟩
  exact (made.recorded.trace.establishes holds start hit).2

end ViveProofs.Typing.Producer
