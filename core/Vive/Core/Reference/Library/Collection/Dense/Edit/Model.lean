-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Call

/-! Dense edits transfer arbitrary residents without disposing of them.
    Every invalid index preserves the whole vector and any result vacancy. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Edit
structure Request where
  items : Array Value
  cap : Nat
  valid : items.size ≤ cap
  fit : cap < 2^64
  mem : Memory
  policy : RunPolicy
  first : UInt64 := 0
  second : UInt64 := 0

namespace Request
variable (r : Request)
abbrev i := r.first.toNat
abbrev j := r.second.toNat
abbrev n := r.items.size
abbrev last := r.n-1
def owner (xs : Array Value) := some (Value.buffer r.cap xs)
def swapArgs (xs : Array Value) : Slots := #[r.owner xs,word r.first,word r.second]
def swap : Adapter.Call :=
  let args := r.swapArgs r.items
  if h : r.i < r.n ∧ r.j < r.n then
    ⟨args,r.mem,r.policy,0,true,r.swapArgs (r.items.swap r.i r.j h.1 h.2),r.mem⟩
  else ⟨args,r.mem,r.policy,0,false,args,r.mem⟩
def popArgs (xs : Array Value) (out : Option Value) : Slots := #[r.owner xs,out]
def pop : Adapter.Call :=
  let args := r.popArgs r.items none
  match r.items.back? with
  | none => ⟨args,r.mem,r.policy,0,false,args,r.mem⟩
  | some x => ⟨args,r.mem,r.policy,0,true,r.popArgs r.items.pop (some x),r.mem⟩

def args (xs : Array Value) (out : Option Value) : Slots := #[r.owner xs,word r.first,out]
def front := r.items.toList.take r.i
def tail := r.items.toList.drop (r.i+1)
theorem lastInside (inside : r.i < r.n) : r.last < r.items.size := by unfold last n at *; omega
def moved (inside : r.i < r.n) := r.items.swap r.i r.last inside (r.lastInside inside)
def remove (stable : Bool) : Adapter.Call :=
  let input := r.args r.items none
  let output :=
    if h : r.i < r.n then
      let xs := if stable then (r.front ++ r.tail).toArray else (r.moved h).pop
      r.args xs (some r.items[r.i])
    else input
  ⟨input,r.mem,r.policy,if stable then r.tail.length else 0,decide (r.i < r.n),output,r.mem⟩

theorem fits : r.n < 2^64 := Nat.lt_of_le_of_lt r.valid r.fit
theorem test : IR.Cmp.lt.eval r.first r.n.toUInt64 = decide (r.i < r.n) := by
  simpa only [UInt64.ofNat_toNat] using cmp_lt r.first.toNat_lt r.fits
theorem split (inside : r.i < r.n) : r.items.toList = r.front ++ r.items[r.i] :: r.tail := by
  unfold front tail
  rw [←Array.getElem_toList,←List.drop_eq_getElem_cons, List.take_append_drop]
theorem back (inside : r.i < r.n) : (r.moved inside).back? = some r.items[r.i] := by
  rw [Array.back?_eq_getElem?,moved,Array.size_swap]
  rw [getElem?_pos,Array.getElem_swap_right]
end Request
end Vive.Core.Reference.Library.Collection.Dense.Edit
