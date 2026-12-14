-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Homes
import Vive.Core.CallFrame
import Vive.Core.CallFrameProof

/-! Intraprocedural dataflow over actual supplied histories. A call edge
exposes the preservation facts proved for that particular return bit.
All reached rows come from a validated solution to the forward equations. -/

namespace Vive.Compiler.Optimization.Flow
open Core Reference Correspondence.Frame

def retention (p : Checked) : CallFrame.Plan :=
  let needs := p.procs.flatMap fun q => Analysis.Indexed.filterMap q.decl.args fun i arg =>
    if arg.live then some (q.decl.name,i) else none
  CallFrame.inferFrom (CallFrame.bodies p) needs

theorem validated : CallFrame.validates p (retention p) = true := CallFrame.inferredFrom_valid p _

/-- Resolve a known write set once for all facts on this edge. -/
@[macro_inline] def survives (plan : Thunk CallFrame.Plan) (op : Op) (ok : Bool) : Nat → Bool :=
  match op with
  | .call .. => fun i => CallFrame.keeps plan.get i ok op
  | .protocol (.recvWord _ d) | .bank (.restore d _) | .bank (.views d _) | .bank (.copy d ..) =>
    fun i => !ok || d != i
  | .protocol _ | .bank (.save ..) | .choice => fun _ => true
  | _ => match Range.writtenSlots ok op with
    | some [] => fun _ => true
    | some [d] => fun i => i != d
    | some changed => fun i => !changed.contains i
    | none => fun i => Homes.stable op i || CallFrame.keeps {} i ok op

theorem keeps (raw : runOp policy s mem op = .ok out) (survived : survives plan op out.ok i = true) :
    out.slots[i]? = s[i]? := by
  unfold survives at survived
  split at survived <;> try contradiction
  cases writes : Range.writtenSlots out.ok op <;> rw [writes] at survived
  · rcases Bool.or_eq_true_iff.mp survived with known|kept
    · exact Homes.sameSlot raw known
    · exact CallFrame.primitive_frame raw kept
  · rename_i changed
    apply Range.reference_writes raw writes i
    cases changed with
    | nil => simp
    | cons d xs => cases xs <;> simpa using survived

theorem scheduled (obs : Provider.Observed d op s ok t) (survived : survives plan op ok i = true) :
    t[i]? = s[i]? := by
  cases obs <;> try rfl
  case cleared => contradiction
  all_goals apply Range.set_other; simpa [survives,ne_comm] using survived

/-- A known comparison contributes one edge. Otherwise keep both
    transfers, even if their destinations coincide. -/
@[inline] def branches (yes no : Nat) (prediction : Option Bool) (step : Bool → α) :=
  let edge := fun ok => (if ok then yes else no, step ok)
  match prediction with
  | some ok => [edge ok]
  | none => [edge true,edge false]

theorem mem_branches {step : Bool → α} (possible : ∀ b, prediction = some b → ok = b) :
    ((if ok then yes else no), step ok) ∈ branches yes no prediction step := by
  cases prediction with
  | none => cases ok <;> simp [branches]
  | some b => simp [branches,possible b rfl]

def Valid (holds : α → Slots → Prop) (q : CheckedProc) (fs : α) (s : Slots) :=
  s.size = q.decl.slots.length ∧ holds fs s

/-- A slot marked by either incoming edge remains marked at the join. -/
def joinSlots (s t : List Nat) := s ++ t.filter (!s.contains ·)

/-- Propose a relation between frames. Its reader checks the initial
    relation and each transition. Source reachability still uses
    `Analysis.forward` and its independent closure proof. -/
@[inline] def propose [BEq α] (size : Nat) (seed : α) (join : α → α → α)
    (advance : Nat → α → List (Nat × α)) :=
  (Analysis.iterate size seed (fun _ _ => join) advance).2

def row [EmptyCollection α] (facts : Option (Array (Option α))) (pc : Nat) :=
  (facts.bind fun table => table[pc]?.join).getD ∅

/-- A closed table can exclude a site. If inference failed, every site
    remains possible. -/
def mayVisit (facts : Option (Array (Option α))) (pc : Nat) : Bool :=
  facts.all fun table => table[pc]?.join.isSome

theorem onVisit {α : Type} {seed : α} [EmptyCollection α] [BEq α] [LawfulBEq α] {holds : α → Slots → Prop}
    {join : α → α → α} {advance : Nat → α → List (Nat × α)}
    (empty : ∀ s, holds ∅ s)
    (merge : ∀ {old out s}, join old out == old → holds out s → holds old s)
    (edge : ∀ {pc fs s j t}, Analysis.Visit (CallFrame.SizedStep plan q policy) start pc s →
      Valid holds q fs s → CallFrame.SizedStep plan q policy pc s j t →
      ∃ f, (j,f) ∈ advance pc fs ∧ Valid holds q f t)
    (path : Analysis.Visit (CallFrame.SizedStep plan q policy) start pc slots)
    (arity : start.size = q.decl.slots.length) (initial : holds seed start) :
    mayVisit (Analysis.forward q.code.size seed join advance) pc ∧
    holds (row (Analysis.forward q.code.size seed join advance) pc) slots := by
  cases result : Analysis.forward q.code.size seed join advance with
  | none => exact ⟨rfl,empty slots⟩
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
    change table[pc]?.join.isSome ∧ holds (table[pc]?.join.getD ∅) slots
    rw [hit]
    exact ⟨rfl,valid⟩

end Vive.Compiler.Optimization.Flow
