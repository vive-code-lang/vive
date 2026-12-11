-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands.Laws

/-! The allocator can select a different home for a value read. Keep
    places, writes, call actuals and literal arguments in their original
    form. Slot and word reads have distinct lookup functions. -/

namespace Vive.Core

structure ReadMap where
  slot : Nat → Nat
  word : Nat → Nat

namespace ReadMap

def operand (r : ReadMap) (role : IR.Role) (i : Nat) :=
  match role with
  | .read => r.slot i
  | _ => i

def argument (r : ReadMap) : Arg → Arg
  | .lit v => .lit v
  | .reg i => .reg (r.word i)

def operation (r : ReadMap) (op : Op) := op.mapOperands r.operand r.argument

def instruction (r : ReadMap) : Instr → Instr
  | .step op y n => .step (r.operation op) y n
  | ins => ins

end ReadMap
end Vive.Core
