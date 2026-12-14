-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Reference.Library.VectorInto.Model

/-! The decision holds the original backing and the prefix. Its missing
    tail leaves room to restore any caller-supplied resident. -/
namespace Vive.Core.Reference.Library.VectorPop
open Machine
open VectorInto (Start Input)

def decision (cap : Nat) (xs : Array Value) := Value.record [.buffer cap xs]

def start (r : Start) : Adapter.Call :=
  let input := #[some (.buffer r.cap r.value),none,none]
  let output := match r.value.back? with
    | none => input
    | some x => #[none,some (decision r.cap r.value.pop),some x]
  ⟨input,r.mem,r.policy,0,r.value.back?.isSome,output,r.mem⟩

abbrev Refill := {r : Input (Array Value × Value) // r.value.1.size < r.cap}

def keep (x : Refill) : Adapter.Call :=
  let r := x.val
  let (xs,tail_) := r.value
  ⟨#[some (decision r.cap xs),some tail_,none],r.mem,r.policy,0,true,
    #[none,none,some (.buffer r.cap (xs.push tail_))],r.mem⟩

def remove (r : Start) : Adapter.Call :=
  ⟨#[some (decision r.cap r.value),none],r.mem,r.policy,0,true,
    #[none,some (.buffer r.cap r.value)],r.mem⟩

def startCode : List Instr :=
  [.step (.take 0 2) 1 3,.step (.pack 1 [0]) 2 2,.ret true,.ret false]

theorem starts (h : Body q startCode 0) (r : Start) : (start r).runs p q 3 := by
  let s : Slots := #[some (.buffer r.cap r.value),none,none]
  have take := take_buffer (slots:=s) (policy:=r.policy) (mem:=r.mem) (buf:=0) (elem:=2)
    (cap:=r.cap) (cells:=r.value) rfl
  dsimp only [Adapter.Call.runs,start]
  rw [frame,entry_vacant_locals h.vacant]
  cases last : r.value.back? with
  | none =>
    rw [last] at take
    apply Returns.extend (n:=2) _ (by decide)
    exact ⟨s,(step (h.site 0) take).trans (ret (h.site 3)),rfl⟩
  | some x =>
    rw [last] at take
    let a : Slots := #[some (.buffer r.cap r.value.pop),none,some x]
    let out := #[none,some (decision r.cap r.value.pop),some x]
    have pack_ : runOp r.policy a r.mem (.pack 1 [0]) = .ok ⟨true,out,r.mem⟩ := rfl
    exact ⟨out,(step (h.site 0) take).trans ((step (h.site 1) pack_).trans (ret (h.site 2))),rfl⟩

def keepCode : List Instr := [.step (.unpack 0 [2]) 1 1,.step (.put 2 1) 2 1,.ret true]

theorem keeps (h : Body q keepCode 0) (r : Refill) : (keep r).runs p q 3 := by
  obtain ⟨⟨cap,⟨xs,tail_⟩,m,policy⟩,room⟩ := r
  let a := #[some (decision cap xs),some tail_,none]
  let b : Slots := #[none,some tail_,some (.buffer cap xs)]
  let t : Slots := #[none,none,some (.buffer cap (xs.push tail_))]
  have open_ : runOp policy a m (.unpack 0 [2]) = .ok ⟨true,b,m⟩ := rfl
  have put : runOp policy b m (.put 2 1) = .ok ⟨true,t,m⟩ := by
    rw [put_at (cap:=cap) (live:=xs) (value:=tail_) rfl rfl,if_pos (show xs.size < cap from room)]
    rfl
  dsimp only [Adapter.Call.runs,keep]
  rw [frame,entry_vacant_locals h.vacant]
  exact ⟨t,(step (h.site 0) open_).trans ((step (h.site 1) put).trans (ret (h.site 2))),rfl⟩

def removeCode : List Instr := [.step (.unpack 0 [1]) 1 1,.ret true]

theorem removes (h : Body q removeCode 0) (r : Start) : (remove r).runs p q 2 := by
  let s := #[some (decision r.cap r.value),none]
  let t := #[none,some (Value.buffer r.cap r.value)]
  have open_ : runOp r.policy s r.mem (.unpack 0 [1]) = .ok ⟨true,t,r.mem⟩ := rfl
  dsimp only [Adapter.Call.runs,remove]
  rw [frame,entry_vacant_locals h.vacant]
  exact ⟨t,(step (h.site 0) open_).trans (ret (h.site 1)),rfl⟩

def start? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation start p q) := do
  let h ← body? q startCode 0
  return ⟨⟨3,0⟩,starts h.down⟩

def keep? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation keep p q) := do
  let h ← body? q keepCode 0
  return ⟨⟨3,0⟩,keeps h.down⟩

def remove? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation remove p q) := do
  let h ← body? q removeCode 0
  return ⟨⟨2,0⟩,removes h.down⟩

end Vive.Core.Reference.Library.VectorPop
