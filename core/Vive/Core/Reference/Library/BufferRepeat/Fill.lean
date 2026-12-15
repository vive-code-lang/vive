-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Primitive

/-! Extending to a length copies the seed only into vacant cells. -/
namespace Vive.Core.IndexedBuffer

theorem fillRange_none (live : Array α) (cap stop : Nat) (seed : α) :
    fillRange live cap none stop seed =
      if stop ≤ cap then some (live ++ (List.replicate (stop-live.size) seed).toArray) else none := by
  unfold fillRange
  simp only [Option.getD_none,Nat.min_le_left,Nat.min_le_right,true_and]
  split <;> try rfl
  apply congrArg some
  apply Array.toList_inj.mp
  simp only [splice,Array.take,Array.drop,Array.toList_append,Array.toList_replicate,
    Array.toList_extract,List.extract_eq_drop_take,List.toList_toArray,List.drop_zero,Nat.sub_zero]
  by_cases more : live.size ≤ stop
  · have empty : live.toList.drop stop = [] := List.drop_eq_nil_of_le (by simpa using more)
    simp [Nat.min_eq_left more,empty]
  · have old := Nat.le_of_not_ge more
    simp [Nat.min_eq_right old,Nat.sub_eq_zero_of_le old]
    rw [List.take_of_length_le (l:=live.toList.drop stop) (by simp),List.take_append_drop]

end Vive.Core.IndexedBuffer

namespace Vive.Core.Reference.Library.BufferRepeat

def args (dst : Option Value) (n : UInt64) (v : Value) : Slots := #[dst,word n,some v]

/-- A scalar word seed also fits the register assignment in a resize caller. -/
def Seed (wordCopy : Bool) (v : Value) := wordCopy = true → ∃ w, v = .word w

namespace Fill
open Machine
variable {xs : Array Value} {n : UInt64} {v : Value} {cap : Nat}

def code : List Instr := [.step (.fillRange 0 none (.reg 1) 2) 1 2,.ret true,.ret false]

abbrev Worker (q : CheckedProc) := Body q code 0
def worker? [DecidableEq Instr] (q : CheckedProc) : Option (PLift (Worker q)) := body? q code 0

def args (cap : Nat) (xs : Array Value) (n : UInt64) (v : Value) :=
  BufferRepeat.args (some (.buffer cap xs)) n v

theorem append :
    runOp policy (args cap xs n v) m (.fillRange 0 none (.reg 1) 2) =
      if n.toNat ≤ cap then
        .ok ⟨true,args cap (xs ++ (List.replicate (n.toNat-xs.size) v).toArray) n v,m⟩
      else .ok ⟨false,args cap xs n v,m⟩ := by
  rw [fillRange_at (cap:=cap) (live:=xs) (a:=none) (b:=n) (v:=v) rfl rfl rfl rfl]
  dsimp only [Option.map]
  rw [IndexedBuffer.fillRange_none]
  by_cases room : n.toNat ≤ cap <;> simp only [room,↓reduceIte] <;> rfl

theorem Worker.fills (c : Worker q) (room : n.toNat ≤ cap) :
    Returns p policy 2 (frame q (args cap xs n v)) m true
      (args cap (xs ++ (List.replicate (n.toNat-xs.size) v).toArray) n v) m := by
  have write := append (policy:=policy) (m:=m) (xs:=xs) (n:=n) (v:=v) (cap:=cap)
  rw [if_pos room] at write
  rw [frame,entry_vacant_locals c.vacant]
  exact ⟨_,(step (c.site 0) write).trans (ret (c.site 1)),rfl⟩

structure Request (wordCopy : Bool) where
  cap : Nat
  live : Array Value
  fit : cap < 2^64
  valid : live.size ≤ cap
  stop : UInt64
  value : Value
  seed : Seed wordCopy value
  mem : Memory
  policy : RunPolicy

def Request.spec (r : Request wordCopy) : Adapter.Call :=
  let frame := fun cells => args r.cap cells r.stop r.value
  let count := r.stop.toNat-r.live.size
  if r.stop.toNat ≤ r.cap then
    ⟨frame r.live,r.mem,r.policy,count,true,frame (r.live ++ (List.replicate count r.value).toArray),r.mem⟩
  else ⟨frame r.live,r.mem,r.policy,0,false,frame r.live,r.mem⟩

def read? [DecidableEq Instr] (wordCopy : Bool) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (Request.spec (wordCopy:=wordCopy)) p q) := do
  let ⟨c⟩ ← worker? q
  return ⟨⟨2,0⟩,fun r => by
    simp only [Adapter.Cost.bound,Nat.zero_mul,Nat.add_zero]
    unfold Request.spec
    dsimp only
    split
    · rename_i room
      exact Worker.fills c room
    · rename_i large
      have no := append (policy:=r.policy) (m:=r.mem) (xs:=r.live) (n:=r.stop) (v:=r.value) (cap:=r.cap)
      rw [if_neg large] at no
      simp only [Adapter.Call.runs]
      rw [frame,entry_vacant_locals c.vacant]
      exact ⟨_,(step (c.site 0) no).trans (ret (c.site 2)),rfl⟩⟩

end Fill
end Vive.Core.Reference.Library.BufferRepeat
