-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Reference.Library.Body
import Vive.Core.Reference.Library.Adapter.Cases

/-! A truncate cursor retains the vector's prefix and capacity. It
    releases the suffix from the front, even for non-scalar values. -/
namespace Vive.Core.Reference.Library.Compaction.Truncate
open Machine
variable {xs : Array Value} {n : UInt64} {cap : Nat}

def code : List Instr :=
  [.step (.compactOpen 2 0 (.reg 1)) 1 5,.step (.compactNext 2 3) 2 4,
   .step (.drop 3) 3 3,.jump 1,.step (.compactClose 0 2) 5 1,.ret true]
abbrev Certificate (q : CheckedProc) := Body q code 2
def read? [DecidableEq Instr] (q : CheckedProc) := body? q code 2

def args (cap : Nat) (xs : Array Value) (n : UInt64) := #[some (.buffer cap xs),word n]
private def full (cap : Nat) (xs : Array Value) (n : UInt64) := #[some (.buffer cap xs),word n,none,none]
private def slots (cap : Nat) (xs : Array Value) (n : UInt64) (holes : Nat) (rest : List Value) (v : Option Value := none) :=
  #[none,word n,some (.compact cap ⟨xs,holes,rest⟩),v]
def kept (xs : Array Value) (n : UInt64) := (xs.toList.take n.toNat).toArray
def discard (m : Memory) (tail : List Value) := tail.foldl (fun m v => release v m) m

/-- Word residents have no nested backing to release. -/
theorem discard_words (m : Memory) (xs : List Value) (words : ∀ x ∈ xs, ∃ w, x = .word w) :
    discard m xs = m := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w,rfl⟩ := words x (by simp)
    change discard (release (.word w) m) xs = m
    rw [release]
    exact ih (fun y h => words y (by simp [h]))

private theorem advance (c : Certificate q) :
    run p policy q m (fuel+3) 1 (slots cap xs n h (x::ys)) =
      run p policy q (release x m) fuel 1 (slots cap xs n (h+1) ys) := by
  let held := slots cap xs n (h+1) ys x
  have next : runOp policy (slots cap xs n h (x::ys)) m (.compactNext 2 3) = .ok ⟨true,held,m⟩ := rfl
  have drop : runOp policy held m (.drop 3) = .ok ⟨true,slots cap xs n (h+1) ys,release x m⟩ := rfl
  exact (step (c.site 1) next).trans ((step (c.site 2) drop).trans (jump (c.site 3)))

private theorem loop (c : Certificate q) (h : Nat) (ys : List Value) :
    Returns p policy (3*ys.length+3) ⟨q,1,slots cap xs n h ys⟩ m true (args cap xs n) (discard m ys) := by
  induction ys generalizing h m with
  | nil =>
    let s := slots cap xs n h []
    have done : runOp policy s m (.compactNext 2 3) = .ok ⟨false,s,m⟩ := rfl
    have close : runOp policy s m (.compactClose 0 2) = .ok ⟨true,full cap xs n,m⟩ := by
      rw [runOp]
      change ((liveAt s 2 >>= _) >>= _) = _
      rw [show liveAt s 2 = .ok (.compact cap ⟨xs,h,([] : List Value)⟩) from rfl]
      simp [bind,pure,Except.bind,Except.pure,Core.Compaction.close,Core.Compaction.finish,
        Core.Compaction.contents,Core.Compaction.pending_size] <;> rfl
    exact ⟨full cap xs n,(step (c.site 1) done).trans ((step (c.site 4) close).trans (ret (c.site 5))),rfl⟩
  | cons x ys ih => exact (ih (h+1) (m:=release x m)).before (advance c)

theorem Certificate.truncate (c : Certificate q) (cap : Nat) (xs : Array Value) (n : UInt64) :
    Returns p policy (3*(xs.size-n.toNat)+4) (frame q (args cap xs n)) m true
      (args cap (kept xs n) n) (discard m (xs.toList.drop n.toNat)) := by
  rw [frame,entry_vacant_locals c.vacant]
  let s := full cap xs n
  have begin_ := compactOpen_at policy s m 0 2 cap xs (.reg 1) n rfl rfl
  by_cases valid : n.toNat ≤ xs.size
  · rw [if_pos valid] at begin_
    have rest := loop (p:=p) (policy:=policy) (m:=m) (n:=n) (cap:=cap) (xs:=kept xs n) c 0 (xs.toList.drop n.toNat)
    rw [List.length_drop,Array.length_toList] at rest
    exact rest.before (step (c.site 0) begin_)
  · rw [if_neg valid] at begin_
    have big : xs.toList.length ≤ n.toNat := by simpa using Nat.le_of_not_ge valid
    simp only [kept,List.take_of_length_le big,List.drop_of_length_le big,Array.toArray_toList]
    exact ⟨s,(step (c.site 0) begin_).trans (ret (c.site 5)),rfl⟩

structure Request where
  cap : Nat
  items : Array Value
  length : UInt64
  mem : Memory
  policy : RunPolicy

def Request.spec (r : Request) : Adapter.Call :=
  let frame := fun cells => args r.cap cells r.length
  let tail := r.items.toList.drop r.length.toNat
  ⟨frame r.items,r.mem,r.policy,tail.length,true,frame (kept r.items r.length),discard r.mem tail⟩

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Request.spec p q) := do
  let c ← read? q
  return ⟨⟨4,3⟩,fun r => by
    simpa only [Request.spec,Adapter.Call.runs,Adapter.Cost.bound,List.length_drop,Array.length_toList,Nat.add_comm] using
      Certificate.truncate (p:=p) (policy:=r.policy) (m:=r.mem) c.down r.cap r.items r.length⟩
end Vive.Core.Reference.Library.Compaction.Truncate
