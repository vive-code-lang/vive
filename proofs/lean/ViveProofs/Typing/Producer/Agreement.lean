-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Retirement.Productive
import ViveProofs.Typing.Producer.Edges

/-! Separate the producer correspondence into the entry frame,
    feasible branch policy and slot effects of a successful transfer.
    These are local facts about the source resolver and allocation.
    Window preflight, propagation and principal masks follow from them. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing
open Vive.Core.Check.Flow (Config Payload Issues Sent promote)

structure Agreement (c : Config) (g : Env) (code : Array Instr) (upper : Flow.AtPC) : Prop where
  start : ∀ s, c.slots.mapM (Check.entrySlot c.scope.decl) = .ok s → s = entry g
  branch : ∀ {pc p op} {r : ReadMap} {y n}, upper pc = some p →
    c.code[pc]? = some (.step op y n) → code[pc]? = some (.step (r.operation op) y n) →
    c.possible pc op = refuses g pc p (r.operation op)
  effect : ∀ {pc p op} {r : ReadMap} {y n} {row : Payload} {held a b}, upper pc = some p →
    c.code[pc]? = some (.step op y n) → code[pc]? = some (.step (r.operation op) y n) →
    Fits g row.live p.frame → Check.Flow.Retirement.Observed c pc op y n row →
    Check.transfer c.scope pc held (Check.Flow.promote c (.step op y n) row).live op = .ok (a,b) →
      a = (advance g {p with frame := row.live} (r.operation op) true).frame ∧
      b = (advance g {p with frame := row.live} (r.operation op) false).frame

private theorem window_before (h : windowed op) : (Check.Flow.promote c (.step op y n) recv).live = recv.live := by
  unfold windowed at h
  split at h <;> try contradiction
  exact congrArg Check.Flow.Payload.live (Check.Flow.promote_no_end rfl)

private theorem mapped_failure (r : ReadMap) (payload : Payload)
    (merge : Check.Flow.Refusal slots op (Check.Flow.promote c (.step op y n) payload).live ordinary out) :
    Failed slots (r.operation op) payload.live ordinary out := by
  have h := failed merge
  unfold Failed at h ⊢
  rw [windowed_eq]
  by_cases win : windowed op
  · rwa [window_before win] at h
  simpa [win] using h

private theorem matched (rule : Agreement c g code upper) (d : Discipline g c.slots good rel)
    (r : ReadMap) (at_ : upper pc = some p)
    (source : c.code[pc]? = some ins) (target : code[pc]? = some (r.instruction ins))
    (h : Fits g row.live p.frame) (sent : Sent c pc (Check.Flow.promote c ins row) ins children) :
    Follows g good pc {p with frame := row.live} (r.instruction ins) →
    Sending g good pc {p with frame := row.live} (r.instruction ins) children rel := by
  intro next
  cases ins with
  | ret ok =>
    cases sent
    exact ⟨by simp,by intro k v edge; cases edge⟩
  | fault =>
    cases sent
    exact ⟨by simp,by intro k v edge; cases edge⟩
  | jump dst =>
    cases sent
    have dst := next _ _ Next.jump
    refine ⟨?_,?_⟩
    · intro e mem; cases List.mem_singleton.mp mem; exact dst
    intro k v edge
    cases edge
    exact ⟨_,List.mem_cons_self,rfl,d.refl h.1⟩
  | step op y n =>
    cases sent
    rename_i a b transfer
    obtain ⟨_,ran,merge⟩ := Check.Flow.transferred transfer
    have branch := rule.branch (r := r) at_ source target
    obtain ⟨success,refusal⟩ := rule.effect (r := r) at_ source target h ⟨_,transfer⟩ ran
    have failed := mapped_failure r row merge
    rw [refusal] at failed
    exact Sending.branches c op _ d next branch success failed

theorem Agreement.sending (rule : Agreement c g code upper) (d : Discipline g c.slots good rel)
    (graph : Allocation.Allocates c.code code) (at_ : upper pc = some p) (fetched : code[pc]? = some ins)
    (fit : Fits g row.live p.frame) (send : Issues c pc row children)
    (next : Follows g good pc {p with frame := row.live} ins) :
    Sending g good pc {p with frame := row.live} ins children rel := by
  obtain ⟨r,op⟩ := graph pc
  rw [fetched] at op
  cases source : c.code[pc]? <;> rw [source] at op <;> try contradiction
  cases Option.some.inj op
  have raw := source
  simp only [Issues,getElem!_def,source] at send
  exact matched rule d r at_ raw fetched fit send next

theorem Agreement.simulates (rule : Agreement c g code upper) (spec : Flow.Solution g code upper)
    (slots : Check.Join.Aligned g c.slots) (graph : Allocation.Allocates c.code code) :
    Simulates c g code upper := by
  refine ⟨rule.start,?_⟩
  intro pc p ins row children at_ fetched fit send
  apply rule.sending (Under.discipline spec slots) graph at_ fetched fit send
  have weak : Weaker g {p with frame := row.live} p := ⟨fit,.inr rfl⟩
  exact fun _ _ edge => Under.next spec at_ weak fetched edge

/-- A principal candidate needs only a local agreement proof for the
    producer's actual masks to be faithful on the allocated graph. -/
theorem Issued.agreement (made : Issued q c t) (best : PrincipalAssignment (env p q.decl plan) q.code upper)
    (rule : Agreement c (env p q.decl plan) q.code upper)
    (inside : pc < q.code.size) (required : RequiredSite (env p q.decl plan) q.code pc) :
    FaithfulRow (env p q.decl plan) q pc :=
  made.faithful best (rule.simulates best.1 made.aligned made.graph) inside required

def Corresponds (p : Checked) (plan : CallFrame.Plan) :=
  ∀ q ∈ p.procs, body q → ∀ upper, PrincipalAssignment (env p q.decl plan) q.code upper →
    ∃ c t, Issued q c t ∧ Agreement c (env p q.decl plan) q.code upper

theorem Corresponds.faithful (src : Corresponds p plan) (typed : Resolved p root plan) : MaskFidelity p plan := by
  intro q member real pc inside needed
  obtain ⟨_,best⟩ := principal_of_resolved typed member real
  obtain ⟨_,_,made,agreement⟩ := src _ member real _ best
  exact made.agreement best agreement inside needed

theorem Corresponds.certifies (src : Corresponds p plan) :
    (certifyWith p root plan).isOk ↔ Resolved p root plan := by
  rw [certifyWith_iff_faithful]
  exact ⟨And.left,fun h => ⟨h,src.faithful h⟩⟩

end ViveProofs.Typing.Producer
