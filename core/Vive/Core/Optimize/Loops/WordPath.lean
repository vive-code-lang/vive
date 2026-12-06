-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.Loops

/-- Find the next instruction, declining cycles of unconditional jumps. -/
def followJumps? (p : CheckedProc) (pc : Nat) : Option Nat := Id.run do
  let mut next := pc
  for _ in [:p.code.size] do
    if let .jump i := p.code[next]! then next := i else return some next
  return none

/-- A typed assignment preserves its source when the representations
    agree and the destination has no narrower value constraint. -/
def copiedOperand? : ScalarInstr → Option Arg
  | .copy i => some (.reg i)
  | .integer ⟨.set,src,dst⟩ a _ => do
    guard (src == dst.rep && dst.unrestricted)
    if let .lit n := a then guard (dst.contains (Int.ofNat n.toNat))
    return a
  | _ => none

inductive WordPath.Assignment where
  | set (dst : Nat) (a : Arg)
  | bin (f : IR.Bin) (dst : Nat) (a b : Arg)

def WordPath.Assignment.op : Assignment → Op
  | .set d a => .set d a
  | .bin f d a b => .bin f d a b

/-- The operations on an actual returning scalar path. Jumps contribute a
    machine step and preserve the frame. Assignments follow their success edge. -/
inductive WordPath (p : CheckedProc) : Nat → List WordPath.Assignment → Prop where
  | done (atPC : p.code[pc]? = some (.ret true)) : WordPath p pc []
  | jump (atPC : p.code[pc]? = some (.jump target)) (rest : WordPath p target ops) :
      WordPath p pc ops
  | assign (atPC : p.code[pc]? = some (.step (.set d a) yes no)) (rest : WordPath p yes ops) :
      WordPath p pc (.set d a :: ops)
  | bin (atPC : p.code[pc]? = some (.step (.bin f d a b) yes no)) (rest : WordPath p yes ops) :
      WordPath p pc (.bin f d a b :: ops)

def WordPath.collect? (p : CheckedProc) : Nat → (pc : Nat) → Option {ops // WordPath p pc ops}
  | 0, _ => none
  | fuel+1, pc => do
    match atPC : (p.code[pc]? : Option Instr) with
    | some (.ret true) => return ⟨[],.done atPC⟩
    | some (.jump target) =>
      let ⟨ops,rest⟩ ← collect? p fuel target
      return ⟨ops,.jump atPC rest⟩
    | some (.step (.set d a) yes _) =>
      let ⟨ops,rest⟩ ← collect? p fuel yes
      return ⟨.set d a :: ops,.assign atPC rest⟩
    | some (.step (.bin f d a b) yes _) =>
      let ⟨ops,rest⟩ ← collect? p fuel yes
      return ⟨.bin f d a b :: ops,.bin atPC rest⟩
    | _ => none

end Vive.Core.Loops
