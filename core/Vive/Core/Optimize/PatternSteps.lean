-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.IR.Comparison

namespace Vive.Core.CheckedProc

/-- Match an instruction while retaining its address in the checked frame. -/
@[inline] def instruction? (p : CheckedProc) (pc : Nat) : Option {i // p.code[pc]? = some i} :=
  p.code[pc]?.pbind fun i hit => some ⟨i, hit⟩

/-- The tested word and its zero and nonzero destinations. -/
@[inline] def zeroBranch? (p : CheckedProc) (pc : Nat) : Option (Nat × Nat × Nat) :=
  let edges i y n := fun zero => (i,if zero then y else n,if zero then n else y)
  match p.code[pc]? with
  | some (.step (.cmp f (.reg i) (.lit k)) y n) => (f.zeroEdge? k false).map (edges i y n)
  | some (.step (.cmp f (.lit k) (.reg i)) y n) => (f.zeroEdge? k true).map (edges i y n)
  | _ => none

/-- The next matched instruction can follow directly or through one jump. -/
inductive DirectOrJump (p : CheckedProc) : Nat → Nat → Prop where
  | stay : DirectOrJump p pc pc
  | jump (hit : p.code[pc]? = some (.jump dst)) : DirectOrJump p pc dst

def followJump (p : CheckedProc) (pc : Nat) : {dst // p.DirectOrJump pc dst} :=
  match atPC : p.code[pc]? with
  | some (.jump dst) => ⟨dst,.jump atPC⟩
  | _ => ⟨pc,.stay⟩

/-- Count ordinary incoming edges, including entry at instruction zero.
    A second edge ends a path private to a single predecessor. -/
def incomingCounts (p : CheckedProc) : Array Nat :=
  let counts := (Array.replicate p.code.size 0).setIfInBounds 0 1
  p.code.foldl (fun ns ins => ins.successors.foldl (fun a pc => a.modify pc (· + 1)) ns) counts

end Vive.Core.CheckedProc
