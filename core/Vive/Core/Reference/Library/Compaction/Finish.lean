-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Compaction.Finish.Cost
import Vive.Core.Reference.Library.Body

/-! The five-instruction finish loop on arbitrary live elements. The
certificate reads the physical procedure before executing its first
instruction. Fuel is counted through the final return. -/
namespace Vive.Core.Reference.Library.Compaction.Finish
open Machine
open Core.Compaction.Finish (Budget cost)

def code : List Instr :=
  [.step (.compactClose 1 0) 4 1,.step (.compactNext 0 2) 2 3,
   .step (.compactKeep 0 2) 1 2,.step (.compactClose 1 0) 4 3,.ret true]

abbrev Certificate (q : CheckedProc) := Body q code 1
def certify? [DecidableEq Instr] (q : CheckedProc) := body? q code 1

abbrev Cursor := Core.Compaction Value

def args (cap : Nat) (c : Cursor) : Slots := #[some (.compact cap c),none]
private def localSlots (cap : Nat) (c : Cursor) : Slots := #[some (.compact cap c),none,none]
def output (cap : Nat) (xs : Array Value) : Slots := #[none,some (.buffer cap xs),none]

abbrev exhausted : Result (Stop × Memory) := .error "value execution exhausted its instruction fuel"

private def Finished (p : Checked) (policy : RunPolicy) (q : CheckedProc) (m : Memory)
    (pc : Nat) (slots : Slots) (cap : Nat) (xs : Array Value) (steps : Nat) :=
  Budget (fun n => run p policy q m n pc slots) exhausted (.ok (.returned true (output cap xs),m)) steps

private theorem Finished.preceding (tail : Finished p policy q m (if ok then yes else no) updated cap xs steps)
    (site : q.code[pc]? = some (.step op yes no)) (raw : runOp policy s m op = .ok ⟨ok,updated,m⟩) :
    Finished p policy q m pc s cap xs (steps+1) :=
  Budget.before tail rfl (fun _ => step site raw)

private theorem returned (h : Certificate q) : Finished p policy q m 4 (output cap xs) cap xs 1 :=
  Budget.one rfl (fun _ => ret (h.site 4))

variable {c : Cursor}

private theorem close : runOp policy (localSlots cap c) m (.compactClose 1 0) =
    .ok (if c.holes = 0 ∨ c.pending.size = 0 then ⟨true,output cap c.finish,m⟩
      else ⟨false,localSlots cap c,m⟩) := by
  rw [runOp,show readCompact (localSlots cap c) 0 = .ok (cap,c) from rfl]
  simp only [bind,Except.bind,Core.Compaction.close]
  by_cases test : c.holes = 0 ∨ c.pending.size = 0 <;> simp only [test,↓reduceIte] <;> rfl

private theorem loop (h : Certificate q) (xs : List Value) (k : Array Value) :
    Finished p policy q m 1 (localSlots cap ⟨k,holes,xs⟩) cap (k.toList ++ xs).toArray (2*xs.length+3) := by
  induction xs generalizing k with
  | nil =>
    let s := localSlots cap ⟨k,holes,([] : List Value)⟩
    have done : runOp policy s m (.compactNext 0 2) = .ok ⟨false,s,m⟩ := rfl
    have end_ : runOp policy s m (.compactClose 1 0) = .ok ⟨true,output cap (k.toList ++ []).toArray,m⟩ := by
      simp [s,close,Core.Compaction.finish,Core.Compaction.contents]
    exact ((returned h).preceding (h.site 3) end_).preceding (h.site 1) done
  | cons x xs ih =>
    let s := localSlots cap ⟨k,holes,x::xs⟩
    let t : Slots := #[some (.compact cap ⟨k,holes+1,xs⟩),none,some x]
    have take : runOp policy s m (.compactNext 0 2) = .ok ⟨true,t,m⟩ := rfl
    have keep : runOp policy t m (.compactKeep 0 2) = .ok ⟨true,localSlots cap ⟨k.push x,holes,xs⟩,m⟩ := rfl
    have cycle := ((ih (k.push x)).preceding (h.site 2) keep).preceding (h.site 1) take
    simpa [s,Nat.mul_add,List.append_assoc] using cycle

theorem Certificate.exact (h : Certificate q) (c : Cursor) :
    Budget (fun n => exec p policy n (frame q (args cap c)) [] m) exhausted
      (.ok (.returned true (output cap c.finish),m)) (cost c) := by
  rw [frame,entry_vacant_locals h.vacant]
  change Finished p policy q m 0 (localSlots cap c) cap c.finish (cost c)
  have raw := close (m := m) (cap := cap) (policy := policy) (c := c)
  unfold cost
  split
  · rw [if_pos ‹_›] at raw
    exact (returned h).preceding (h.site 0) raw
  · rw [if_neg ‹_›] at raw
    obtain ⟨k,n,u,rfl⟩ := c.as_mk
    simpa [Core.Compaction.finish,Core.Compaction.contents] using ((loop h u k).preceding (h.site 0) raw)

end Vive.Core.Reference.Library.Compaction.Finish
