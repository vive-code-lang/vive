-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands.Laws
import Vive.Core.Typing.Environment

/-! The operands of the same instruction are traversed by both
    source inspection and the Reference machine. -/
namespace Vive.Core.Typing.Traversal

def registers : Arg → List Nat
  | .lit _ => []
  | .reg i => [i]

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

theorem optional_run (arg : Option Arg) (s : Indices) :
    (arg.mapM recordArg).run s = (arg, (s.1, (arg.map registers).getD [] ++ s.2)) := by
  cases arg <;> rfl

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

theorem packing : operands (.pack d ids) = (ids.reverse.map (.take,·) ++ [(.write,d)],[]) := by
  simp [operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,recordSlot_run,slots_run]

theorem openScalar : operands (.openScalar d fn args) =
    ((OpenArg.reads args).reverse.map (.read,·) ++ [(.write,d)],[]) := by
  simp [operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,recordSlot_run,OpenArg.reads_state,slots_run]

theorem unpacking : operands (.unpack d ids) = (ids.reverse.map (.write,·) ++ [(.take,d)],[]) := by
  simp [operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,recordSlot_run,slots_run]

theorem fromWords : operands (.fromWords d args) = ([(.write,d)],args.reverse.flatMap registers) := by
  simp [operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,recordSlot_run,args_run]

theorem table : operands (.host (.table d h rows)) =
    (rows.reverse.map (.address,·) ++ [(.address,h),(.write,d)],[]) := by
  simp [operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,recordSlot_run,slots_run]

def windowRegisters (w : CallWindow) := registers w.count ++ registers w.start

private def recordWindow (w : CallWindow) : StateM Indices CallWindow := do
  return ⟨w.position, ← recordArg w.start, ← recordArg w.count, w.stride⟩

private theorem window_regs (ws : List CallWindow) (s : Indices) :
    (ws.mapM recordWindow).run s = (ws, (s.1, ws.reverse.flatMap windowRegisters ++ s.2)) := by
  induction ws generalizing s with
  | nil => rfl
  | cons x rest ih =>
    rw [List.mapM_cons]
    simp only [StateT.run_bind, StateT.run_pure, ih]
    simp [recordWindow, windowRegisters, recordArg_run, StateT.run_bind, StateT.run_pure]

theorem calling : operands (.call name ts xs ws) = (xs.reverse.map (.actual,·), ws.reverse.flatMap windowRegisters) := by
  rw [operands_eq]
  change ((do
      let slots ← xs.mapM (recordSlot .actual)
      let windows ← ws.mapM recordWindow
      pure (Op.call name ts slots windows) : StateM Indices Op).run ([], [])).2 = _
  simp [StateT.run_bind, StateT.run_pure, slots_run, window_regs]

end Vive.Core.Typing.Traversal
