-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Walk

/-! A descending storage traversal with its actual element index
available at every nested call. -/
namespace Vive.C.Resources.Threaded

/-- The remaining counter is the array index placed in the suspended
    descriptor. Descend from the high end, preserving every unmarked cell. -/
def indexed (visit : Nat → Visit α β) : Nat → List Bool → List α → Option (List α × List β)
  | _, [],xs => some (xs,[])
  | _,_ :: _,[] => none
  | pos,b :: bits,x :: xs => do
    let (next,log) ← indexed visit (pos+1) bits xs
    if !b then return (x :: next,log)
    let (v,more) ← visit pos x
    return (v :: next,log ++ more)

theorem indexed_constant (visit : Visit α β) (base : Nat) (bits : List Bool) (cells : List α) :
    indexed (fun _ => visit) base bits cells = walk visit bits cells := by
  induction bits generalizing base cells with
  | nil => rfl
  | cons b bits ih => cases cells <;> simp [indexed,walk,ih]

end Vive.C.Resources.Threaded
