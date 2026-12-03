-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Traversal
import Vive.Core.Reference.Typing.Frame
import Vive.Core.Reference.FrameOccupancy.Ready.Operands

/-! Operand roles and word arguments are read from the same traversal as
    resolution and register allocation. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (WordOperand layout)

def consumes (r : IR.Role) := r matches .read | .address | .take | .update

def Sources (g : Env) (f : Frame) (op : Op) :=
  ∀ x ∈ (operands op).1, consumes x.1 → (row g f)[x.2]! = .data (layout g.records (g.ty x.2))

theorem sources (h : Reads g f op) : Sources g f op := by
  rintro ⟨role, i⟩ mem use_
  apply live_fact
  have access := (h.2.1 _ mem).1
  cases role <;> first | contradiction | exact access | exact access.1

def WordArgs (g : Env) (f : Frame) (op : Op) := ∀ i ∈ (operands op).2, WordOperand (row g f) (.reg i)

def scalarInt (op : Op) := op matches .scalar _ (.integer ..)

theorem wordArgs (types : HasOperands g op) (h : Reads g f op) (other : scalarInt op = false) : WordArgs g f op := by
  intro i hit
  have word : g.ty i = .word := (types.2.2 i hit).2.resolve_left (by change ¬scalarInt op; simp [other])
  simp only [WordOperand]
  rw [live_fact (h.1 i hit), word]
  exact .inr rfl

export Typing.Traversal (registers Indices recordSlot recordArg operands_eq recordSlot_run recordArg_run args_run slots_run)

theorem word_registers : (∀ i ∈ registers arg, WordOperand a (.reg i)) ↔ WordOperand a arg := by
  cases arg <;> simp [registers, WordOperand]

theorem word_args_list {xs : List Arg} : (∀ i ∈ xs.reverse.flatMap registers, WordOperand a (.reg i)) ↔
    ∀ x ∈ xs, WordOperand a x := by
  simp only [List.mem_flatMap, List.mem_reverse]
  constructor
  · exact fun all x hx => word_registers.mp (fun i hi => all i ⟨x, hx, hi⟩)
  · rintro all i ⟨x, hx, hi⟩
    exact word_registers.mpr (all x hx) i hi

/-- Reduce the allocation traversal to the physical inputs of a constructor. -/
macro "operand_facts" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp [Sources, WordArgs, operands_eq, Operation.traverse, ScalarOp.traverse, consumes,
    StateT.run_bind, StateT.run_pure, recordSlot_run, recordArg_run, args_run, slots_run,
    -List.mem_append, -List.mem_flatMap, List.forall_mem_append, word_args_list, word_registers] $loc)

end Vive.Core.Reference.Typed
