-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.PatternSteps

/-! Lower an unsigned shift-to-zero counting loop to the bit length of its
    incoming word. Each omitted iteration writes only the word and a distinct
    accumulator. Entry through a retained interior label still executes normally. -/
namespace Vive.Core.ShiftRuns

/-- A successful update advances directly or through one jump. -/
def Link (p : CheckedProc) (pc dst : Nat) (op : Op) :=
  ∃ y n, p.code[pc]? = some (.step op y n) ∧ p.DirectOrJump y dst

private def lap (p : CheckedProc) (start stop : Nat) (a b : Op) :=
  ∃ mid, Link p start mid a ∧ Link p mid stop b

structure Loop (p : CheckedProc) (head : Nat) where
  word : Nat
  accumulator : Nat
  increment : UInt64
  finish : Nat
  first : Nat
  distinct : word ≠ accumulator
  test : p.zeroBranch? head = some (word,finish,first)
  path :
    let shift := Op.bin .shr word (.reg word) (.lit 1)
    let bump := Op.bin .add accumulator (.reg accumulator) (.lit increment)
    lap p first head shift bump ∨ lap p first head bump shift

def find? {p : CheckedProc} (test : p.zeroBranch? head = some (x,finish,first)) :
    Option (Loop p head) := do
  let ⟨.step a i _,one⟩ ← p.instruction? first | none
  let mid := p.followJump i
  let ⟨.step b j _,two⟩ ← p.instruction? mid.val | none
  let tail := p.followJump j
  if back : tail.val = head then
    let path : lap p first head a b :=
      ⟨mid,⟨_,_,one,mid.property⟩,⟨_,_,two,back ▸ tail.property⟩⟩
    if a matches .bin .shr .. then complete a b (.inl path)
    else complete b a (.inr path)
  else none
where
  complete (s b : Op) (path : lap p first head s b ∨ lap p first head b s) :
      Option (Loop p head) := do
    let .bin .shr dst (.reg src) (.lit 1) := s | none
    let .bin .add a (.reg srcA) (.lit d) := b | none
    if h : dst = x ∧ src = x ∧ srcA = a ∧ x ≠ a then
      return ⟨x,a,d,finish,first,h.2.2.2,test,by simpa only [h.1,h.2.1,h.2.2.1] using path⟩
    none

end Vive.Core.ShiftRuns
