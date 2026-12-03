-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Homes
import Vive.Core.CallFrameProof

/-! Intraprocedural dataflow over actual supplied histories. A call edge
exposes the preservation facts proved for that particular return bit.
All reached rows come from a validated solution to the forward equations. -/

namespace Vive.Compiler.Optimization.Flow
open Core Reference Correspondence.Frame

def retention (p : Checked) : CallFrame.Plan :=
  let needs := p.procs.flatMap fun q => q.decl.args.zipIdx.filterMap fun (arg,i) =>
    if arg.live then some (q.decl.name,i) else none
  CallFrame.inferFrom (CallFrame.bodies p) needs

theorem validated : CallFrame.validates p (retention p) = true := CallFrame.inferredFrom_valid p _

def survives (plan : Thunk CallFrame.Plan) (op : Op) (ok : Bool) (i : Nat) : Bool :=
  match op with
  | .call .. => CallFrame.keeps plan.get i ok op
  | .bank (.save ..) | .choice => true
  | _ => Homes.stable op i || CallFrame.keeps {} i ok op

theorem keeps (raw : runOp policy s mem op = .ok out) (survived : survives plan op out.ok i = true) :
    out.slots[i]? = s[i]? := by
  unfold survives at survived
  split at survived
  · cases raw
  · cases raw
  · cases raw
  · rcases Bool.or_eq_true_iff.mp survived with known|kept
    · exact Homes.sameSlot raw known
    · exact CallFrame.primitive_frame raw kept

theorem scheduled (obs : Provider.Observed d op s ok t) (survived : survives plan op ok i = true) :
    t[i]? = s[i]? := by
  unfold survives at survived
  split at survived
  · cases obs
  · cases obs; rfl
  · cases obs; rfl
  · rcases Bool.or_eq_true_iff.mp survived with known|kept
    · exact Homes.sameScheduled obs known
    · exact CallFrame.scheduled_frame obs kept

def Valid (holds : List α → Slots → Prop) (q : CheckedProc) (fs : List α) (s : Slots) :=
  s.size = q.decl.slots.length ∧ holds fs s

def row (facts : Option (Array (Option (List α)))) (pc : Nat) :=
  (facts.bind fun table => table[pc]?.join).getD []

theorem onVisit {α : Type} {seed : List α} [BEq α] [LawfulBEq α] {holds : List α → Slots → Prop}
    {join : List α → List α → List α} {advance : Nat → List α → List (Nat × List α)}
    (empty : ∀ s, holds [] s)
    (merge : ∀ {old out s}, join old out == old → holds out s → holds old s)
    (edge : ∀ {pc fs s j t}, Analysis.Visit (CallFrame.SizedStep plan q policy) start pc s →
      Valid holds q fs s → CallFrame.SizedStep plan q policy pc s j t →
      ∃ f, (j,f) ∈ advance pc fs ∧ Valid holds q f t)
    (path : Analysis.Visit (CallFrame.SizedStep plan q policy) start pc slots)
    (arity : start.size = q.decl.slots.length) (initial : holds seed start) :
    holds (row (Analysis.forward q.code.size seed join advance) pc) slots := by
  cases result : Analysis.forward q.code.size seed join advance with
  | none => exact empty slots
  | some table =>
    let good pc fs s := Valid holds q fs s ∧ Analysis.Visit (CallFrame.SizedStep plan q policy) start pc s
    have transfer {pc fs s j t} (h : good pc fs s) (step : CallFrame.SizedStep plan q policy pc s j t) :
        ∃ next, (j,next) ∈ advance pc fs ∧ good j next t := by
      obtain ⟨next,found,valid⟩ := edge h.2 h.1 step
      exact ⟨next,found,valid,h.2.next step⟩
    obtain ⟨facts,hit,⟨_,valid⟩,_⟩ := Analysis.closed_facts_at_visit (meaning := good)
      (Analysis.forward_closed result) ⟨⟨arity,initial⟩,.entry⟩
      (fun same h => ⟨⟨h.1.1,merge same h.1.2⟩,h.2⟩) transfer path
    change table[pc]?.join = some facts at hit
    change holds (table[pc]?.join.getD []) slots
    rw [hit]
    exact valid

end Vive.Compiler.Optimization.Flow
