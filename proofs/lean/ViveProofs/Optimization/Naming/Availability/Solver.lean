-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Paths
import ViveProofs.Optimization.Naming.Producer
import ViveProofs.Typing.Producer.Induction

/-! The compiler’s actual worklist preserves occupancy agreement with SSA names through every transfer and join. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing
open ViveProofs.Typing.Producer
open ViveProofs.Typing.Vacancies (PrincipalFacts)

abbrev signaturesOf (c : Check.Flow.Config) := signatures c.scope.program.procs

variable {q : CheckedProc} {c : Check.Flow.Config} {t : Check.Flow.Arrivals} {p : Checked} {plan : CallFrame.Plan}
variable {facts : Facts} {pc : Nat} {pt : Point} {op : Vive.Core.Op}
variable (made : Issued q c t) (links : Links p q c) (best : PrincipalFacts (env p q.decl plan) q.code facts)

include made links in
theorem observed (visit : ProcFlow.Visited c.code pc) (legal : Check.MergeableFrame (env p q.decl plan).slots pt.frame)
    (run : InspectedAt (env p q.decl plan) c pc pt (.step op y n)) :
    let g := env p q.decl plan
    Covers g q.decl c.code (signaturesOf c) pc (retire g pt.frame op) op := by
  let g := env p q.decl plan
  obtain ⟨raw,r,found,rfl,ready_,_,ok⟩ := run
  have ty := ((links.operands plan found).resolved.check (fun i => (made.ty i).symm) made.args ok)
  have before := ready_.formed legal
  have scope : Bound (signaturesOf c) g := fun _ _ hit => bound made.unique links.calls links.inputs hit
  refine producer ty before.1 ?_ ok scope visit found
  intro n ts args ws src
  subst raw
  exact links.call_duties made links.origins before ty ok

abbrev Actual (g : Env) (d : Proc) (c : Check.Flow.Config) := Valid g d c.code (signaturesOf c)

include made links best in
theorem maintained : Maintained (env p q.decl plan) c q.code facts (Actual (env p q.decl plan) q.decl c) := by
  let g := env p q.decl plan
  let inventory := cfg q.decl c.code (signaturesOf c)
  have pos : 0 < c.code.size := made.graph.size ▸ links.graph.entry
  refine ⟨Valid.start pos,fun left right a b e => a.join b left right e,?_⟩
  intro pc pt ins legal active valid fetch run k out next
  have seen := source_visit made.graph (PrincipalFacts.visited best (Array.getElem?_eq_some_iff.mp fetch).1 active)
  have inf := links.graph.edges _ (Array.mem_of_getElem? fetch)
  have inside : k < c.code.size := by
    rw [←made.graph.size]
    cases next <;> first | exact inf | exact inf.1 | exact inf.2
  obtain ⟨r,mapped⟩ := made.graph pc
  obtain ⟨raw,hit,eq⟩ := Option.map_eq_some'.mp (mapped.symm.trans fetch)
  have arc {b} (member : (k,b) ∈ SSA.successors ins) : (Dynamic.edges inventory).enters k (.from pc b) := by
    rw [←eq,successors_eq] at member
    exact enters seen hit inside member
  cases next with
  | jump =>
    cases raw <;> try contradiction
    refine valid.send valid.windows (arc (b:=.success) List.mem_cons_self) (unchanged ?_)
    rw [effect_at seen hit]
    rfl
  | preflight w =>
    exact valid.send valid.windows (arc (member_preflight w)) preflight
  | @success op y n =>
    have before := valid.retire op
    exact before.send (before.windows.result _) (arc member_success) ((observed (pt:=pt) made links seen legal run).2 true)
  | @refusal op y n may =>
    have before := valid.retire op
    exact before.send (before.windows.result _) (arc (member_refusal may)) ((observed (pt:=pt) made links seen legal run).2 false)

include made links best in
theorem holds (ok : FormedBody p q plan) (here : t pc = some row) : Actual (env p q.decl plan) q.decl c pc row.live :=
  ok.maintains made links best (maintained made links best) here

include made links best in
theorem inspected (ok : FormedBody p q plan) (here : t pc = some row) (fetch : q.code[pc]? = some (.step op y n)) :
    let g := env p q.decl plan
    Actual g q.decl c pc (retire g row.live op) ∧ Covers g q.decl c.code (signaturesOf c) pc (retire g row.live op) op := by
  have formed := (ok.closed made links best).1 pc row here
  have seen := source_visit made.graph (PrincipalFacts.visited best formed.bound formed.view)
  have raw := ok.inspectedAt made links formed (made.recorded.checked _ _ here) fetch
  exact ⟨(holds made links best ok here).retire op,observed (pt:=view facts pc row.live) (op:=op) made links seen formed.legal raw⟩

end ViveProofs.Optimization.Naming.Availability
