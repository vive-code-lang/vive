import Vive.Core.Optimize.PatternSteps
import Vive.Core.Optimize.WordUpdate

/-! Recognize a counted loop which stores one invariant word in consecutive fields. -/
namespace Vive.Core.RepeatedStores

structure Loop (p : CheckedProc) (head : Nat) where
  view : Nat
  index : Nat
  count : Nat
  value : Arg
  layout : ByteLayout
  finish : Nat
  distinct : [view,index,count].Nodup
  invariant : value ≠ .reg index ∧ value ≠ .reg count
  steps : ∃ first second latch no,
    p.code[head]? = some (.step (.byteStore view (.reg index) value layout) first no) ∧
    WordUpdate.Pair p first second latch index count layout.bytes.toUInt64 (-1) ∧
    p.zeroBranch? latch = some (count,finish,head)

def find? (p : CheckedProc) (head : Nat) : Option (Loop p head) := do
  let ⟨.step (.byteStore view (.reg index) value layout) first no, store⟩ ← p.instruction? head | none
  let a ← WordUpdate.read? p first
  let b ← WordUpdate.read? p a.yes
  let ⟨(count,finish,back), test⟩ ← (p.zeroBranch? b.yes).attach
  if independent : back = head ∧ [view,index,count].Nodup ∧ value ≠ .reg index ∧ value ≠ .reg count then
    let updates ← a.pair? b index count layout.bytes.toUInt64 (-1)
    return ⟨view,index,count,value,layout,finish,independent.2.1,independent.2.2,
      first,a.yes,b.yes,no,store,updates.down,independent.1 ▸ test⟩
  none

end Vive.Core.RepeatedStores
