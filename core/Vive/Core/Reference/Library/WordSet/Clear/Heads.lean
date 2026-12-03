-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Clear.Model

/-! The metadata loop stores zero into each bucket head, in
    order, preserving the remaining link words and owner id. -/
namespace Vive.Core.Reference.Library.WordSet.Clear

namespace Heads
private def code : List Instr :=
  [.step (.bin .add 2 (.reg 1) (.lit 1)) 1 1,.step (.set 3 (.lit 0)) 2 2,
   .step (.cmp .lt (.reg 3) (.reg 2)) 3 6,.step (.store 0 (.reg 3) (.lit 0)) 4 7,
   .step (.bin .add 3 (.reg 3) (.lit 1)) 5 5,.jump 2,.ret true,.ret false]
abbrev Certificate (q : CheckedProc) := Body q code 2
def certify? [DecidableEq Instr] (q : CheckedProc) := body? q code 2
def args (d : Directory) := #[some d.owner,word (mask d.cap)]
def output (d : Directory) := args (reset d)
def cost (cap : Nat) := 4*dirs cap+4
private def slots (d : Directory) (i : Nat) :=
  #[some (Clear.step d i).owner,word (mask d.cap),word (dirs d.cap).toUInt64,word i.toUInt64]

open Machine
private theorem enter (c : Certificate q) (d : Directory) :
    exec p policy (fuel+2) (frame q (args d)) [] m = run p policy q m fuel 2 (slots d 0) := by
  let f := #[some d.owner,word (mask d.cap),none,none]
  let s := f.set! 2 (word (dirs d.cap).toUInt64)
  have a : runOp policy f m (.bin .add 2 (.reg 1) (.lit 1))=.ok ⟨true,s,m⟩ := by
    have eq : (dirs d.cap).toUInt64=mask d.cap+1 := by simp [mask]
    unfold s; rw [eq]; rfl
  rw [frame,entry_vacant_locals c.vacant]
  calc
    _ = run p policy q m (fuel+1) 1 s := Library.step (c.site 0) a
    _ = _ := by rw [slots,Clear.initial]; exact Library.step (ok:=true) (c.site 1) rfl

private theorem next (c : Certificate q) (d : Directory) (h : d.cap≤limit) (lt : i < dirs d.cap) :
    run p policy q m (fuel+4) 2 (slots d i) = run p policy q m fuel 2 (slots d (i+1)) := by
  let current := Clear.step d i
  let s := slots d i
  let f := s.set! 0 (some (Clear.step d (i+1)).owner)
  have cmp : runOp policy s m (.cmp .lt (.reg 3) (.reg 2))=.ok ⟨true,s,m⟩ := by
    have fit := dir_fit h
    have v := (cmp_lt (Nat.lt_trans lt fit) fit).trans (decide_eq_true lt)
    rw [←v]; rfl
  have store : runOp policy s m (.store 0 (.reg 3) (.lit 0))=.ok ⟨true,f,m⟩ := by
    have l : liveAt s 0=.ok current.owner := rfl
    unfold f
    rw [←Clear.advance]
    exact Directory.store (p:=WordSet.start i) l h lt rfl rfl
  have add : runOp policy f m (.bin .add 3 (.reg 3) (.lit 1))=.ok ⟨true,slots d (i+1),m⟩ := by
    unfold slots; rw [show (i+1).toUInt64=i.toUInt64+1 by simp]; rfl
  calc
    _ = run p policy q m (fuel+3) 3 s := Library.step (c.site 2) cmp
    _ = run p policy q m (fuel+2) 4 f := Library.step (c.site 3) store
    _ = run p policy q m (fuel+1) 5 (slots d (i+1)) := Library.step (c.site 4) add
    _ = _ := jump (c.site 5)
private theorem loop (c : Certificate q) (d : Directory) (h : d.cap≤limit) (sum : i+n=dirs d.cap) :
    Returns p policy (4*n+2) ⟨q,2,slots d i⟩ m true (output d) m := by
  induction n generalizing i with
  | zero =>
    have eq : i=dirs d.cap := sum
    let f := slots d i
    have test : runOp policy f m (.cmp .lt (.reg 3) (.reg 2))=.ok ⟨false,f,m⟩ := by
      have v : IR.Cmp.lt.eval i.toUInt64 (dirs d.cap).toUInt64=false := by simp [IR.Cmp.eval,eq]
      rw [←v]; rfl
    refine ⟨f,(Library.step (c.site 2) test).trans (ret (c.site 6)),?_⟩
    unfold f slots; rw [eq,finished]; rfl
  | succ n ih =>
    exact (ih (i:=i+1) (by omega)).before (next c d h (by omega))
theorem Certificate.resets (c : Certificate q) (d : Directory) (h : d.cap≤limit) :
    Returns p policy (cost d.cap) (frame q (args d)) m true (output d) m :=
  (loop c d h (Nat.zero_add _)).before (enter c d)
end Heads

end Vive.Core.Reference.Library.WordSet.Clear
