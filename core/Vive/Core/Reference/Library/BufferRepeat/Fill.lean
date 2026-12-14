-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Effects
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Primitive

/-! The reserved suffix receives copies of one value. A word
    specialization copies the seed with a register assignment. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Fill
open Machine
variable {xs : Array Value} {n : UInt64} {v : Value} {cap : Nat}

def code (wordCopy : Bool) : List Instr :=
  [.step (.capacity 3 0) 1 1,.step (.cmp .le (.reg 1) (.reg 3)) 2 9,
   .step (.len 4 0) 3 3,.step (.cmp .lt (.reg 4) (.reg 1)) 4 7,
   .step (seedOp wordCopy 5) 5 5,.step (.put 0 5) 6 8,
   .jump 2,.ret true,.step (.drop 5) 9 9,.ret false]

abbrev Worker (q : CheckedProc) (wordCopy : Bool) := Body q (code wordCopy) 3
def worker? [DecidableEq Instr] (wordCopy : Bool) (q : CheckedProc) : Option (PLift (Worker q wordCopy)) :=
  body? q (code wordCopy) 3

def args (cap : Nat) (xs : Array Value) (n : UInt64) (v : Value) :=
  BufferRepeat.args (some (.buffer cap xs)) n v
private def slots (cap : Nat) (xs : Array Value) (n : UInt64) (v : Value) :=
  #[some (.buffer cap xs),word n,some v,word cap.toUInt64,word xs.size.toUInt64,none]

private def measured (cap : Nat) (xs : Array Value) (n : UInt64) (v : Value) :=
  #[some (.buffer cap xs),word n,some v,word cap.toUInt64,none,none]

private theorem enter (c : Worker q wordCopy) (fit : cap < 2^64) :
    run p policy q m (fuel+2) 0 (entrySlots q (args cap xs n v)) =
      run p policy q m fuel (if n.toNat ≤ cap then 2 else 9) (measured cap xs n v) := by
  let first := #[some (Value.buffer cap xs),word n,some v,none,none,none]
  let next := measured cap xs n v
  have capacity : runOp policy first m (.capacity 3 0) = .ok ⟨true,next,m⟩ := rfl
  have cmp : runOp policy next m (.cmp .le (.reg 1) (.reg 3)) =
      .ok ⟨decide (n.toNat ≤ cap),next,m⟩ := by
    rw [show decide (n.toNat ≤ cap) = decide (n ≤ cap.toUInt64) by
      simp [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' fit]]; rfl
  rw [entry_vacant_locals c.vacant]
  change run p policy q m (fuel+2) 0 first = _
  rw [step (c.site 0) capacity,if_pos rfl,step (c.site 1) cmp]
  simp [next]

private theorem advance (c : Worker q wordCopy) (seed : Seed wordCopy v) (h : xs.size < n.toNat) (room : n.toNat ≤ cap) :
    run p policy q m (fuel+5) 3 (slots cap xs n v) =
      run p policy q m fuel 3 (slots cap (xs.push v) n v) := by
  let s := slots cap xs n v
  let t := s.set! 5 (some v)
  let u := s.set! 0 (some (.buffer cap (xs.push v)))
  have lt : decide (xs.size.toUInt64 < n) = true := by simp [UInt64.lt_iff_toNat_lt,cast (Nat.le_of_lt h),h]
  have cmp : runOp policy s m (.cmp .lt (.reg 4) (.reg 1)) = .ok ⟨true,s,m⟩ := by rw [←lt]; rfl
  have dup_ : runOp policy s m (seedOp wordCopy 5) = .ok ⟨true,t,m⟩ := by
    cases wordCopy
    · rfl
    · obtain ⟨_,rfl⟩ := seed rfl
      rfl
  have put : runOp policy t m (.put 0 5) = .ok ⟨true,u,m⟩ := by
    rw [put_at (show liveAt t 0 = .ok (.buffer cap xs) from rfl)
      (show liveAt t 5 = .ok v from rfl),if_pos (by omega)]
    rfl
  have size : runOp policy u m (.len 4 0) = .ok ⟨true,slots cap (xs.push v) n v,m⟩ := rfl
  exact (step (c.site 3) cmp).trans ((step (c.site 4) dup_).trans
    ((step (c.site 5) put).trans ((jump (c.site 6)).trans (step (c.site 2) size))))

private theorem loop (c : Worker q wordCopy) (seed : Seed wordCopy v) (eq : k = n.toNat-xs.size)
    (fit : xs.size < 2^64) (room : n.toNat ≤ cap) :
    Returns p policy (5*k+2) ⟨q,3,slots cap xs n v⟩ m true
      (args cap (xs ++ (List.replicate k v).toArray) n v) m := by
  induction k generalizing xs with
  | zero =>
    simp only [List.replicate_zero,show ([] : List Value).toArray = #[] from rfl,Array.append_empty]
    let s := slots cap xs n v
    have no : decide (xs.size.toUInt64 < n) = false := by
      simp [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' fit,show ¬xs.size < n.toNat by omega]
    have cmp : runOp policy s m (.cmp .lt (.reg 4) (.reg 1)) = .ok ⟨false,s,m⟩ := by rw [←no]; rfl
    exact ⟨s,(step (c.site 3) cmp).trans (ret (c.site 7)),rfl⟩
  | succ k ih =>
    have rest := ih (xs := xs.push v) (by simp; omega) (by have := n.toNat_lt; simp; omega)
    rw [List.replicate_succ,←List.push_append_toArray]
    exact rest.before (advance c seed (by omega) room)

theorem Worker.fills (c : Worker q wordCopy) (seed : Seed wordCopy v) (fit : cap < 2^64)
    (valid : xs.size ≤ cap) (room : n.toNat ≤ cap) :
    Returns p policy (5*(n.toNat-xs.size)+5) (frame q (args cap xs n v)) m true
      (args cap (xs ++ (List.replicate (n.toNat-xs.size) v).toArray) n v) m := by
  have size : runOp policy (measured cap xs n v) m (.len 4 0) = .ok ⟨true,slots cap xs n v,m⟩ := rfl
  have run_ := loop (p:=p) (policy:=policy) (m:=m) (xs:=xs) c seed rfl (by omega) room
  have start := enter (fuel:=5*(n.toNat-xs.size)+3) (p:=p) (policy:=policy) (m:=m)
    (n:=n) (xs:=xs) (v:=v) c fit
  rw [if_pos room] at start
  exact (run_.before (step (c.site 2) size)).before start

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
  let worker ← worker? wordCopy q
  return ⟨⟨5,5⟩,fun r => by
    unfold Request.spec
    dsimp only
    split
    · rename_i room
      simpa only [Adapter.Call.runs,Adapter.Cost.bound,Nat.add_comm] using
        Worker.fills (p:=p) (policy:=r.policy) (m:=r.mem) worker.down r.seed r.fit r.valid room
    · rename_i large
      have start := enter (fuel:=1) (p:=p) (policy:=r.policy) (m:=r.mem)
        (n:=r.stop) (xs:=r.live) (v:=r.value) worker.down r.fit
      rw [if_neg large] at start
      have done : Returns p r.policy 1 ⟨q,9,measured r.cap r.live r.stop r.value⟩
          r.mem false (args r.cap r.live r.stop r.value) r.mem := ⟨_,ret (worker.down.site 9),rfl⟩
      exact (done.before start).extend (show 3 ≤ 5 by decide)⟩

end Vive.Core.Reference.Library.BufferRepeat.Fill
