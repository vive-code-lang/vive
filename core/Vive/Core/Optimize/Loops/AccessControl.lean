-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.ControlFlow.Layout

namespace Vive.Core.Loops.AccessSummary

/-- The continuing exits of a checked instruction after applying the scalar
    and window obligations at that instruction. Unvisited PCs have no choice. -/
inductive Choice where
  | yes | no | both
  deriving Inhabited

def Choice.edges (p : CheckedProc) (choices : Array (Option Choice)) (pc : Nat) : Option (List Nat) :=
  match choices[pc]?.join, p.code[pc]? with
  | some _,some (.ret true) => some []
  | some _,some (.jump dst) => some [dst]
  | some choice,some (.step _ success refusal) =>
    some (match choice with | .yes => [success] | .no => [refusal] | .both => [success,refusal])
  | _,_ => none

private def closedAt (p : CheckedProc) (order : ControlFlow.Layout (p.code.map Instr.successors))
    (choices : Array (Option Choice)) (pc : Nat) :=
  if choices[pc]?.join.isSome then
    (Choice.edges p choices pc).any fun next =>
      decide (order.position pc < order.order.size) && next.all fun dst =>
        choices[dst]?.join.isSome && decide (order.position pc < order.position dst)
  else true

/-- All admitted source paths end at a successful return. The reference
    operation determines the concrete choice, slot values and memory. -/
structure Control (p : CheckedProc) where
  order : ControlFlow.Layout (p.code.map Instr.successors)
  choices : Array (Option Choice)
  entry : choices[0]?.join.isSome = true
  closed : ∀ pc < choices.size, closedAt p order choices pc = true

def Control.certify? (p : CheckedProc) (order : ControlFlow.Layout (p.code.map Instr.successors))
    (choices : Array (Option Choice)) : Option (Control p) :=
  if h : choices[0]?.join.isSome && (List.range choices.size).all (closedAt p order choices) then
    some ⟨order,choices,(Bool.and_eq_true_iff.mp h).1,fun pc hp =>
      List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 pc (List.mem_range.mpr hp)⟩
  else none

theorem Control.edges_at (c : Control p) (live : c.choices[pc]?.join.isSome = true) :
    ∃ edges, Choice.edges p c.choices pc = some edges ∧ c.order.position pc < c.order.order.size ∧
      ∀ dst ∈ edges, c.choices[dst]?.join.isSome = true ∧ c.order.position pc < c.order.position dst := by
  have inside : pc < c.choices.size := by
    by_cases h : pc < c.choices.size
    · exact h
    · rw [Array.getElem?_eq_none (Nat.not_lt.mp h)] at live
      contradiction
  have closed := c.closed pc inside
  simp only [closedAt,live,if_true] at closed
  cases chosen : Choice.edges p c.choices pc with
  | none => simp [chosen] at closed
  | some edges =>
    simp [chosen] at closed
    exact ⟨edges,rfl,closed⟩

theorem Choice.returns (done : Choice.edges p choices pc = some []) :
    p.code[pc]? = some (.ret true) := by
  unfold Choice.edges at done
  cases c : choices[pc]?.join with
  | none => rw [c] at done; contradiction
  | some dir =>
    rw [c] at done
    cases i : p.code[pc]? with
    | none => rw [i] at done; contradiction
    | some instr =>
      rw [i] at done
      cases instr with
      | fault | jump => simp at done
      | step => cases dir <;> simp at done
      | ret ok => cases ok <;> first | rfl | simp at done

end Vive.Core.Loops.AccessSummary
