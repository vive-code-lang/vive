-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.CheckedProc

/-- Match an instruction while retaining its address in the checked frame. -/
@[inline] def instruction? (p : CheckedProc) (pc : Nat) : Option {i // p.code[pc]? = some i} :=
  p.code[pc]?.pbind fun i hit => some ⟨i, hit⟩

/-- The next matched instruction can follow directly or through one jump. -/
def DirectOrJump (p : CheckedProc) (pc dst : Nat) : Prop :=
  pc = dst ∨ p.code[pc]? = some (.jump dst)

def followJump (p : CheckedProc) (pc : Nat) : {dst // p.DirectOrJump pc dst} :=
  match atPC : p.code[pc]? with
  | some (.jump dst) => ⟨dst, Or.inr atPC⟩
  | _ => ⟨pc, Or.inl rfl⟩

end Vive.Core.CheckedProc
