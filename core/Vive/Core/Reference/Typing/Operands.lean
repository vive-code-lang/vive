-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

def registers : Arg → List Nat
  | .lit _ => []
  | .reg i => [i]

theorem word_registers : (∀ i ∈ registers arg, WordOperand a (.reg i)) ↔ WordOperand a arg := by
  cases arg <;> simp [registers, WordOperand]

abbrev Indices := List (IR.Role × Nat) × List Nat

def recordSlot (role : IR.Role) (i : Nat) : StateM Indices Nat := fun s => (i, (⟨role,i⟩ :: s.1, s.2))
def recordArg (arg : Arg) : StateM Indices Arg := fun s => (arg, (s.1, registers arg ++ s.2))

theorem operands_eq (op : Op) : operands op = ((op.traverse recordSlot recordArg).run ([], [])).2 := by
  have args : (fun a => show StateM Indices Arg from do
      modify (fun s => match a with | .lit _ => s | .reg i => (s.1,i :: s.2))
      return a) = recordArg := by funext a s; cases a <;> rfl
  exact congrArg (fun v => ((op.traverse recordSlot v).run ([], [])).2) args

theorem recordSlot_run : (recordSlot r i).run s = (i, (⟨r,i⟩ :: s.1, s.2)) := rfl
theorem recordArg_run : (recordArg x).run s = (x, (s.1, registers x ++ s.2)) := rfl

theorem args_run (args : List Arg) (s : Indices) :
    (args.mapM recordArg).run s = (args, (s.1, args.reverse.flatMap registers ++ s.2)) := by
  induction args generalizing s with
  | nil => rfl
  | cons x rest ih => simp [StateT.run_bind, StateT.run_pure, recordArg_run, ih]

theorem slots_run (r : IR.Role) (ids : List Nat) (s : Indices) :
    (ids.mapM (recordSlot r)).run s = (ids, (ids.reverse.map (r,·) ++ s.1, s.2)) := by
  induction ids generalizing s with
  | nil => rfl
  | cons x rest ih => simp [StateT.run_bind, StateT.run_pure, recordSlot_run, ih]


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
