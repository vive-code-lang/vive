-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Tests

/-! Combine the full-ring and directional paths with the scoped
    public result. The number of Reference steps has a uniform bound
    because a long turn uses at most three interval moves. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Rotate
open Adapter

private def paths [DecidableEq Instr] (q : Operation) (p : Checked) : Flow.Flexible (scheme (α:=α) q) p where
  all := Phase.all
  covers := Phase.covers
  reader k := {compare := compare q k, calculate := calculate q k, primitive := primitive q k, worker := worker p q k}
  sound := sound q

private structure Worker (α : Type) [Resident α] (p : Checked) (proc : CheckedProc) (q : Operation) where
  vacant : VacantLocals proc 9
  proof : Flow.Proof (scheme (α:=α) q).invariant p proc
private def worker? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Worker α p proc q) :=
  if h : VacantLocals proc 9 then (Flow.Flexible.certify? (paths q p) proc).map (Worker.mk h) else none

private def Worker.cost (c : Worker α p proc q) : Cost := ⟨c.proof.rate*13,0⟩
private theorem Worker.rotates (c : Worker α p proc q) (r : Request α) :
    Returns p r.policy (c.cost.bound (q.work r)) (Machine.frame proc (params q r.deq r.a)) r.mem
      (decide (enabled r)) (params q (q.result r) r.a) r.mem := by
  let e := env q _ (initial q r)
  have enter : entrySlots proc (params q r.deq r.a) = e.slots ((args q .head).enter 9) := by
    rw [Env.enter _ _ c.vacant]; rfl
  rw [Machine.frame,enter,show c.cost.bound (q.work r)=c.proof.rate*13 by simp [cost,Cost.bound]]
  have run := c.proof.runs ⟨.start (route q r),initial q r⟩
  simp only [Flow.Invariant.run,Flow.Scheme.invariant,scheme,site,Flow.Site.locate,
    Flow.Site.eval,goal,budget,initial] at run
  exact run

namespace Public
private def allowed (r : Request α) := decide (enabled r)
private def env (q : Operation) (x : Sample (allowed (α:=α)) s) : Env Unit Bool where
  scalar _ := x.val.a
  object b := if b then (q.result x.val).owner else x.val.deq.owner
  policy := x.val.policy
  memory _ := x.val.mem
  units := q.work x.val

private def raw (q : Operation) (k : Bool) : Template Unit Bool := #[.object k,.word (.ref ()),.word (.lit q.reverse)]
private def summary (c : Rotate.Worker α p proc q) : Summary (env (α:=α) q (s:=s)) p (entry (env q) proc (raw q false)) m :=
  ⟨s,raw q true,m,c.cost,false,fun x => by
    have run := c.rotates x.val
    have eq : decide (enabled x.val) = s := x.property
    rw [eq] at run; exact run,by intro no; contradiction⟩

def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) : Cases (q.spec (α:=α)) Bool Unit Bool p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify := allowed
  world _ := env q
  pattern s :=
    ⟨#[.object false,.word (.ref ()),.vacant,.vacant],true,#[.object true,.word (.ref ()),.word (.lit (if s then 0 else 1)),.word (.lit 0)],0⟩
  meaning s x := by
    have eq : decide (enabled x.val) = s := x.property
    unfold Operation.spec
    cases s
    · rw [if_neg (of_decide_eq_false eq)]; rfl
    · rw [if_pos (of_decide_eq_true eq)]; rfl
  reader _ := {worker := fun proc f _ => do
    if h : f = raw q false then
      let c ← worker? (α:=α) p proc q
      return h ▸ summary c
    none}
end Public

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  ScalarCall.certify? (Public.cases_ p q) proc false .one

end Rotate

end Vive.Core.Reference.Library.WordDeque
