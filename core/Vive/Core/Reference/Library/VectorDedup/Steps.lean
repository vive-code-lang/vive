-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Model

namespace Vive.Core.Reference.Library.VectorDedup
open Machine
open VectorInto (Input)

def nextCode : List Instr :=
  [.step (.unpack 0 [4,3]) 1 1, .step (.compactNext 4 2) 2 4,
   .step (.pack 1 [4]) 3 3, .ret true, .step (.pack 0 [4,3]) 5 5, .ret false]

abbrev Pairs (q : CheckedProc) := Body q nextCode 1

theorem Pairs.executes (h : Pairs q) (r : Request) : (next r).runs p q 4 := by
  obtain ⟨cap,⟨kept,gaps,earlier,xs⟩,m,policy⟩ := r
  let w := Window.mk kept gaps earlier xs
  let a := #[some (w.scan cap),none,none,none,none]
  let b := #[none,none,none,some earlier,some (Value.compact cap (w.cursor 1))]
  have split_ : runOp policy a m (.unpack 0 [4,3]) = .ok ⟨true,b,m⟩ := rfl
  cases xs with
  | nil =>
    have read : runOp policy b m (.compactNext 4 2) = .ok ⟨false,b,m⟩ := rfl
    have back : runOp policy b m (.pack 0 [4,3]) = .ok ⟨true,a,m⟩ := rfl
    dsimp only [Adapter.Call.runs,next]
    rw [frame,entry_vacant_locals h.vacant]
    exact ⟨a,(step (h.site 0) split_).trans ((step (h.site 1) read).trans ((step (h.site 4) back).trans (ret (h.site 5)))),rfl⟩
  | cons later rest =>
    let v := Window.mk kept gaps earlier rest
    let c := #[none,none,some later,some earlier,some (Value.compact cap (v.cursor 2))]
    let out := #[none,some (v.pair cap),some later,some earlier,none]
    have read : runOp policy b m (.compactNext 4 2) = .ok ⟨true,c,m⟩ := rfl
    have save : runOp policy c m (.pack 1 [4]) = .ok ⟨true,out,m⟩ := rfl
    dsimp only [Adapter.Call.runs,next]
    rw [frame,entry_vacant_locals h.vacant]
    exact ⟨out,(step (h.site 0) split_).trans ((step (h.site 1) read).trans ((step (h.site 2) save).trans (ret (h.site 3)))),rfl⟩

def sameCode : List Instr :=
  [.step (.unpack 0 [3]) 1 1, .step (.pack 2 [3,1]) 2 2, .ret true]

abbrev Skips (q : CheckedProc) := Body q sameCode 1

theorem Skips.executes (h : Skips q) (r : Request) : (same r).runs p q 3 := by
  let w := r.value
  let a := #[some (w.pair r.cap),some w.earlier,none,none]
  let b := #[none,some w.earlier,none,some (Value.compact r.cap (w.cursor 2))]
  let c := #[none,none,some (w.skip.scan r.cap),none]
  have split_ : runOp r.policy a r.mem (.unpack 0 [3]) = .ok ⟨true,b,r.mem⟩ := rfl
  have save : runOp r.policy b r.mem (.pack 2 [3,1]) = .ok ⟨true,c,r.mem⟩ := rfl
  dsimp only [Adapter.Call.runs,same]
  rw [frame,entry_vacant_locals h.vacant]
  exact ⟨c,(step (h.site 0) split_).trans ((step (h.site 1) save).trans (ret (h.site 2))),rfl⟩

def distinctCode : List Instr :=
  [.step (.unpack 0 [4]) 1 1, .step (.compactKeep 4 2) 2 1, .step (.pack 3 [4,1]) 3 3, .ret true]

abbrev Keeps (q : CheckedProc) := Body q distinctCode 1

theorem Keeps.executes (h : Keeps q) (r : Input (Window × Value)) : (distinct r).runs p q 4 := by
  obtain ⟨cap,⟨w,later⟩,m,policy⟩ := r
  let a := #[some (w.pair cap),some later,some w.earlier,none,none]
  let b := #[none,some later,some w.earlier,none,some (Value.compact cap (w.cursor 2))]
  let c := #[none,some later,none,none,some (Value.compact cap ((w.keep later).cursor 1))]
  let out := #[none,none,none,some ((w.keep later).scan cap),none]
  have split_ : runOp policy a m (.unpack 0 [4]) = .ok ⟨true,b,m⟩ := rfl
  have put : runOp policy b m (.compactKeep 4 2) = .ok ⟨true,c,m⟩ := rfl
  have save : runOp policy c m (.pack 3 [4,1]) = .ok ⟨true,out,m⟩ := rfl
  dsimp only [Adapter.Call.runs,distinct]
  rw [frame,entry_vacant_locals h.vacant]
  exact ⟨out,(step (h.site 0) split_).trans ((step (h.site 1) put).trans ((step (h.site 2) save).trans (ret (h.site 3)))),rfl⟩

def next? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation next p q) := do
  let cert ← body? q nextCode 1
  return ⟨⟨4,0⟩,Pairs.executes cert.down⟩

def same? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation same p q) := do
  let cert ← body? q sameCode 1
  return ⟨⟨3,0⟩,Skips.executes cert.down⟩

def distinct? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation distinct p q) := do
  let cert ← body? q distinctCode 1
  return ⟨⟨4,0⟩,Keeps.executes cert.down⟩

end Vive.Core.Reference.Library.VectorDedup
