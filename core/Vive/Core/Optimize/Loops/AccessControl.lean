-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Core.IR.Program
import Vive.ControlFlow.Layout

namespace Vive.Core.Loops.AccessSummary

/-- The continuing exits of a checked instruction after applying the scalar
    and window obligations at that instruction. Unvisited PCs have no choice. -/
inductive Choice where
  | yes | no | both
  deriving Inhabited

@[inline] private def Choice.selected (choice : Choice) : Option Instr → Option (List Nat)
  | some (.ret true) => some []
  | some (.jump dst) => some [dst]
  | some (.step _ success refusal) =>
    some (match choice with | .yes => [success] | .no => [refusal] | .both => [success,refusal])
  | _ => none

def Choice.edges (p : CheckedProc) (choices : Array (Option Choice)) (pc : Nat) : Option (List Nat) :=
  choices[pc]?.join.bind (·.selected p.code[pc]?)

private abbrev Closed (p : CheckedProc) (order : ControlFlow.Layout (p.code.map Instr.successors))
    (choices : Array (Option Choice)) :=
  Certification.Every choices fun pc row => row.all fun choice =>
    (choice.selected p.code[pc]?).any fun next =>
      let source := order.position pc
      decide (source < order.order.size) && next.all fun dst =>
        choices[dst]?.join.isSome && decide (source < order.position dst)

/-- All admitted source paths end at a successful return. The reference
    operation determines the concrete choice, slot values and memory. -/
structure Control (p : CheckedProc) where
  order : ControlFlow.Layout (p.code.map Instr.successors)
  choices : Array (Option Choice)
  entry : choices[0]?.join.isSome = true
  closed : Closed p order choices

def Control.certify? (p : CheckedProc) (order : ControlFlow.Layout (p.code.map Instr.successors))
    (choices : Array (Option Choice)) : Option (Control p) :=
  if h : choices[0]?.join.isSome ∧ Closed p order choices then
    some ⟨order,choices,h.1,h.2⟩
  else none

theorem Control.edges_at (c : Control p) (live : c.choices[pc]?.join.isSome = true) :
    ∃ edges, Choice.edges p c.choices pc = some edges ∧ c.order.position pc < c.order.order.size ∧
      ∀ dst ∈ edges, c.choices[dst]?.join.isSome = true ∧ c.order.position pc < c.order.position dst := by
  obtain ⟨choice,hit⟩ := Option.isSome_iff_exists.mp live
  have closed := c.closed (Option.join_eq_some.mp hit)
  cases selected : choice.selected p.code[pc]? with
  | none => simp [selected] at closed
  | some edges =>
    simp [selected] at closed
    exact ⟨edges,by rw [Choice.edges,hit]; exact selected,closed⟩

theorem Choice.returns (done : Choice.edges p choices pc = some []) :
    p.code[pc]? = some (.ret true) := by
  obtain ⟨dir,_,hit⟩ := Option.bind_eq_some.mp done
  cases i : p.code[pc]? with
  | none => simp [selected,i] at hit
  | some instr =>
    cases instr with
    | fault | jump => simp [selected,i] at hit
    | step => cases dir <;> simp [selected,i] at hit
    | ret ok => cases ok <;> first | rfl | simp [selected,i] at hit

end Vive.Core.Loops.AccessSummary
