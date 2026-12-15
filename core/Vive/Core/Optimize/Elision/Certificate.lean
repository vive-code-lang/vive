-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Core.Optimize.Loops.Projection
import Vive.Core.Optimize.Elision.Address
import Vive.Core.Optimize.Elision.Rule
import Std.Data.TreeMap.Basic

/-! Check a table of inequalities against every incoming edge of a scope. -/
namespace Vive.Core.Optimizer.Elision

abbrev Row := List Form

private def recorded (g : Form) : Row → Bool
  | [] => false
  | f :: rest => f.subsumes g || recorded g rest

def Row.entails (row : Row) (g : Form) :=
  g.obvious || recorded g row

/-- An obvious bound needs no row. Otherwise a fact with the same
    linear part and no larger offset suffices. -/
theorem Row.entails_iff {row : Row} {g : Form} : row.entails g ↔
    g.obvious ∨ ∃ f ∈ row, f.offset ≤ g.offset ∧ f.terms = g.terms := by
  have found : recorded g row ↔ ∃ f ∈ row, f.offset ≤ g.offset ∧ f.terms = g.terms := by
    induction row <;> simp [recorded,Form.subsumes, *]
  simp [entails,found]

structure Edge where
  writes : Option (List Nat)
  delayed : Thunk (List Rule)

@[inline] def Edge.rules (e : Edge) := e.delayed.get

@[simp] theorem Edge.rules_mk (writes : Option (List Nat)) (f : Unit → List Rule) :
    (Edge.mk writes (Thunk.mk f)).rules = f () := rfl

def Edge.ofOp (len : Nat) (inputs : Frames) (op : Op) (ok : Bool) : Edge :=
  ⟨Elision.writes inputs op ok,Thunk.mk fun _ => Rule.instruction len op ok⟩

private abbrev unchanged : Edge :=
  ⟨some [],Thunk.mk fun _ => []⟩

def edges (len : Nat) (inputs : Frames) (ins : Instr) : List (Nat × Edge) :=
  ins.mapEdges unchanged fun ok op => .ofOp len inputs op ok

@[inline] private def pending (len : Nat) (inputs : Frames) (ok : Bool) (op : Op) : Thunk Edge :=
  Thunk.mk fun _ => ⟨Elision.writes inputs op ok,Thunk.pure (Rule.instruction len op ok)⟩

/-- Search tries reductions first. Delay each predecessor's frame
    effects and rules together until its first use. -/
@[inline] def pendingEdges (len : Nat) (inputs : Frames) (ins : Instr) : List (Nat × Thunk Edge) :=
  ins.mapEdges (Thunk.pure unchanged) (pending len inputs)

theorem pendingEdges_eq (len : Nat) (inputs : Frames) (ins : Instr) :
    (pendingEdges len inputs ins).map (fun (dst,e) => (dst,e.get)) = edges len inputs ins := by
  cases ins <;> rfl

/-- Keep one representative when both physical edges supply the same
    evidence at the same instruction. -/
@[inline] def coalesceEdges (out : List (Nat × α)) (same : α → α → Bool) :=
  match out with
  | [a,b] => if a.1 == b.1 && same a.2 b.2 then [a] else out
  | _ => out

/-- These assignments have the same write set and arithmetic rules on both exits. -/
private def sameBounds : Op → Bool
  | .set .. | .bin .. | .len .. | .select .. => true
  | _ => false

private theorem sameBounds_eq (h : sameBounds op) :
    Edge.ofOp len inputs op true = Edge.ofOp len inputs op false := by
  unfold sameBounds at h
  split at h <;> first | contradiction | rfl

def searchEdges (len : Nat) (inputs : Frames) (ins : Instr) :=
  coalesceEdges (pendingEdges len inputs ins) fun _ _ =>
    match ins with
    | .step op .. => sameBounds op
    | _ => false

@[inline] private def directEdges (len : Nat) (inputs : Frames) (ins : Instr) : List (Nat × Thunk Edge) :=
  match ins with
  | .step op y n =>
    (y,pending len inputs true op) ::
      if y == n && sameBounds op then [] else [(n,pending len inputs false op)]
  | _ => pendingEdges len inputs ins

/-- Avoid allocating the delayed effect of an identical exit. -/
@[csimp] private theorem searchEdges_eq : searchEdges = directEdges := by
  funext len inputs ins
  cases ins with
  | step op y n =>
    simp only [directEdges,searchEdges,coalesceEdges,pendingEdges,Instr.mapEdges,
      IR.Instruction.mapEdges]
    split <;> rfl
  | _ => rfl

theorem mem_searchEdges : edge ∈ (searchEdges len inputs ins).map (fun (dst,e) => (dst,e.get)) ↔
    edge ∈ edges len inputs ins := by
  unfold searchEdges
  cases ins with
  | jump _ | ret _ | fault => rfl
  | step op y n =>
    simp only [coalesceEdges,pendingEdges,Instr.mapEdges,IR.Instruction.mapEdges]
    split
    · rename_i same
      simp only [Bool.and_eq_true,beq_iff_eq] at same
      obtain ⟨rfl,equal⟩ := same
      change edge ∈ [(y,Edge.ofOp len inputs op true)] ↔
        edge ∈ [(y,Edge.ofOp len inputs op true),(y,Edge.ofOp len inputs op false)]
      simp [sameBounds_eq equal]
    · rfl

/-- Inspect both physical outcomes, even when they target the same instruction. -/
@[inline] def allEdges (ins : Instr) (jump : Nat → Bool) (step : Nat → Bool → Op → Bool) : Bool :=
  match ins with
  | .jump d => jump d
  | .step op y n => step y true op && step n false op
  | .ret _ | .fault => true

def Edge.alternatives (e : Edge) (g : Form) (hints : List Nat) : List Row :=
  match e.writes with
  | none => []
  | some slots =>
    let reduced := e.rules.flatMap fun r => (r.factors g hints).filterMap (r.reduce g slots)
    if g.Untouched slots then reduced ++ [[g]] else reduced

def Edge.Justifies (e : Edge) (row : Row) (hints : List Nat) (g : Form) : Prop :=
  ∃ needs ∈ e.alternatives g hints, ∀ f ∈ needs, row.entails f

/-- Forward an unchanged bound before forcing any instruction rules.
    Stop at the first sufficient reduction without building a list of alternatives. -/
instance {e : Edge} : Decidable (e.Justifies row hints g) :=
  let checked : Bool := match e.writes with
    | none => false
    | some slots =>
      (decide (g.Untouched slots) && row.entails g) ||
        e.rules.any fun r => (r.factors g hints).any fun k =>
          (r.reduce g slots k).any (fun (needs : Row) => needs.all row.entails)
  decidable_of_iff (checked = true) (by
    have same : checked = (e.alternatives g hints).any (fun needs => needs.all row.entails) := by
      cases source : e.writes with
      | none => simp [checked,Edge.alternatives,source]
      | some slots =>
        by_cases keep : g.Untouched slots <;>
          simp [checked,Edge.alternatives,source,keep,Option.any,Bool.or_comm] <;> rfl
    simp only [Edge.Justifies,same,List.any_eq_true,List.all_eq_true])

abbrev Rows := Std.TreeMap Nat Row
abbrev Hints := Std.HashMap Nat (List Nat)

/-- Unguarded workers start at PC zero. A guarded copy starts after its
    gate and can use those premises only inside that copy. -/
structure Scope where
  entry : Row := []
  region : Option Loops.Projection := none

abbrev Scope.start (s : Scope) : Nat := s.region.elim 0 (·.first)
abbrev Scope.member (s : Scope) (pc : Nat) := s.region.all (·.contains pc)

/-- With no terms to cancel or hinted factors, a constant travels
    unchanged to entry. Subtracting descriptor lower bounds cannot
    cancel a negative extent coefficient. -/
@[inline] def Scope.excludes (scope : Scope) (hints : Hints) (g : Form) :=
  scope.entry.isEmpty && (if g.terms.isEmpty then hints.isEmpty && g.offset < 0
    else g.terms.any Terms.negativeSize)

/-- Each fact at the target of a selected edge must follow from its source row.
    Passing the slot count keeps its computation outside the instruction loop. -/
private def EdgesHold (len : Nat) (inputs : Frames) (dst : Nat → Prop)
    (rows : Rows) (facts : Nat → Row) (hints : Nat → List Nat) (pc : Nat) (ins : Instr) : Prop :=
  ∀ edge ∈ edges len inputs ins, dst edge.1 →
    ∀ g ∈ facts edge.1, edge.2.Justifies (rows.getD pc []) (hints pc) g

abbrev Transfers (len : Nat) (inputs : Frames) (code : Array Instr)
    (src dst : Nat → Prop) (rows : Rows) (facts : Nat → Row) (hints : Nat → List Nat) : Prop :=
  Certification.Every code fun pc ins => src pc → EdgesHold len inputs dst rows facts hints pc ins

/-- Skip unrelated successors before computing either exit's frame effects. -/
@[inline] private def transfer (dst : Nat → Prop) [DecidablePred dst] (rows : Rows)
    (facts : Nat → Row) (hints : Nat → List Nat) (pc target : Nat) (make : Unit → Edge) : Bool :=
  if dst target then
    let goals := facts target
    if goals.isEmpty then true else
      let e := make ()
      let row := rows.getD pc []
      let ks := hints pc
      goals.all fun g => decide (e.Justifies row ks g)
  else true

private theorem transfer_ok {dst : Nat → Prop} [DecidablePred dst] :
    transfer dst rows facts hints pc target make ↔ dst target →
      ∀ g ∈ facts target, (make ()).Justifies (rows.getD pc []) (hints pc) g := by
  unfold transfer
  split
  · cases facts target <;> simp_all [List.all_eq_true]
  · simp_all

@[inline] instance [DecidablePred dst] :
    Decidable (EdgesHold len inputs dst rows facts hints pc ins) := by
  let test :=
    let check := transfer dst rows facts hints pc
    let same := match ins with
      | .step op y n => y == n && sameBounds op
      | _ => false
    allEdges ins (fun d => check d fun _ => unchanged) fun d ok op =>
      (!ok && same) || check d (fun _ => .ofOp len inputs op ok)
  exact decidable_of_iff test (by
    unfold EdgesHold
    cases ins with
    | jump _ | ret _ | fault => simp [test,allEdges,transfer_ok,edges]
    | step op y n =>
      by_cases same : y = n ∧ sameBounds op
      · obtain ⟨rfl,both⟩ := same
        simp [test,allEdges,transfer_ok,edges,both,sameBounds_eq both]
      · simp [test,allEdges,transfer_ok,edges,same])

/-- Validate all predecessor obligations using only checked frame code.
    A cyclic argument is legitimate only if every entering edge establishes
    it and every backedge preserves it. -/
abbrev Closed (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints) (rows : Rows) : Prop :=
  let inside := fun pc => scope.member pc = true
  (∀ g ∈ rows.getD scope.start [], scope.entry.entails g) ∧
    Transfers p.decl.slots.length inputs p.code inside inside rows (rows.getD · []) (hints.getD · [])

@[inline] instance : Decidable (Closed p inputs scope hints rows) := by
  refine @instDecidableAnd _ _ inferInstance ?_
  rcases scope with ⟨_,_ | r⟩
  · infer_instance
  · exact r.decideWithin p.code _

structure Certificate (p : CheckedProc) (inputs : Frames) (scope : Scope) where
  rows : Rows
  checked : ∃ hints, Closed p inputs scope hints rows

def Certificate.admits (proof : Certificate p inputs scope) (pc : Nat) (a : Access) :=
  (proof.rows.getD pc []).entails (.fits a)

def verify (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints)
    (rows : Rows) : Option (Certificate p inputs scope) :=
  if rows.isEmpty then some ⟨{},hints,by simp [Closed,Transfers,EdgesHold,Certification.Every]⟩
  else if ok : Closed p inputs scope hints rows then some ⟨rows,hints,ok⟩ else none

/-- Only an inspected worker retains the rows behind its approved PCs. -/
structure Sites (p : CheckedProc) (frames : Frames) (scope : Scope := {}) where
  pcs : Std.HashSet Nat := {}
  observed : Rows := {}
  checked : ∀ pc a, pcs.contains pc = true → p.code[pc]?.bind Access.atInstr = some a →
    ∃ c : Certificate p frames scope, c.admits pc a := by simp

/-- Facts established on every external edge to a loop can differ from
    the values at its backedges. The supporting table still closes on
    the entire graph, so earlier exits and later re-entry are covered. -/
abbrev External (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (facts : Row) (rows : Rows) : Prop :=
  (head = 0 → facts.all Form.obvious) ∧
    Transfers p.decl.slots.length .opaque p.code (fun pc => inside.contains pc = false) (· = head)
      rows (fun _ => facts) (fun _ => [])

def AtEntry (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (facts : Row) : Prop :=
  facts.all Form.obvious ∨ ∃ c : Certificate p .opaque {}, External p head inside facts c.rows

end Vive.Core.Optimizer.Elision
