-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Advance.Worker
import ViveProofs.Libraries.BTree.Traversal.Position

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Side

def code (advance : String) : List Instr :=
  [.step (.unpack 1 [4, 5]) 1 1,
   .step (.set 6 (.lit 0)) 2 2,
   .step (.call advance [] [0, 4, 5, 2, 6] []) 3 5,
   .step (.bin .add 3 (.reg 6) (.lit 1)) 4 4,
   .jump 6,
   .step (.set 3 (.lit 0)) 6 6,
   .step (.pack 1 [4, 5]) 7 7,
   .ret true]

structure Layout (p : Checked) (q : CheckedProc) where
  step : Target p
  body : Body q (code step.name) 3
  next_ : Advance.Layout p step.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 2
  return ⟨t,(← body? q (code t.name) 3).down,← Advance.inspect p t.proc⟩

def args (v : Arena) (s : Tape) (r : UInt64) (init : Nat) := #[ref v.table,some s.value,word r,reg init]
def state (v : Arena) (s : Tape) (r : UInt64) (k : Nat) (b : Bank) :=
  (((b.set 0 (ref v.table)).set 1 (some s.value)).put 2 r).set 3 (reg k)
def open_ (v : Arena) (s : Tape) (r : UInt64) (k : Nat) (b : Bank) :=
  (((state v s r k b).set 1 none).set 4 s.path.slot).set 5 (reg s.used)

def result (v : Arena) (s : Tape) (r : UInt64) (k : Nat) (m : Memory) : Post := fun ok vals final_ =>
  ∃ out, ok = true ∧ vals = args v out r (handleAt v r k) ∧ final_=m ∧ Prepared v r out k ∧ s.path.Same out.path

private theorem pack (w : Layout p q) (v : Arena) (s : Tape) (ready : Prepared v r t k)
    (same : s.path.Same t.path) (b : Bank) : At p pol q 7 6 m (open_ v t r (handleAt v r k) b) (result v s r k m) := by
  let out := state v t r (handleAt v r k) ((b.set 4 none).set 5 none)
  refine At.advance (w.body.site 6) (ok:=true) (t:=out) (after:=m) rfl ?_
  exact At.finish (w.body.site 7) (args v t r (handleAt v r k)) rfl ⟨t,rfl,rfl,rfl,ready,same⟩

theorem worker (w : Layout p q) (v : Arena) (s : Tape) (r : UInt64) (k init : Nat) (ready : Current v r s k) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v s r init)) m true (args v out r (handleAt v r k)) m ∧
      Prepared v r out k ∧ s.path.Same out.path := by
  let g := region v r s.path.size
  have bound : k ≤ v.n := ready.stack.bound
  have ran : Produces p pol (Machine.frame q (args v s r init)) m (result v s r k m) := by
    let b := Bank.empty
    refine Produces.start w.body (n:=7) (s:=state v s r init b) ?_ rfl
    refine At.advance (w.body.site 0) (ok:=true) (t:=open_ v s r init b) (after:=m) rfl ?_
    refine At.write (w.body.site 1) 6 0 rfl ?_
    cases sel : visit v r k with
    | none =>
      have no := Current.spent ready sel
      have here : Prepared v r s k := ⟨bound,by simpa [after,sel] using ready⟩
      obtain ⟨_,done⟩ := Advance.empty (pol:=pol) (m:=m) w.next_ g s no (reg 0)
      refine At.call w.step (w.body.site 2) id done rfl (by exact Nat.le_refl 5) (restore_keep rfl) ?_
      refine At.compute (w.body.site 5) 3 (show (0 : UInt64)=(handleAt v r k).toUInt64 by simp [handleAt,sel]) rfl ?_
      exact At.rebase (pack w v s here (.refl _)) rfl
    | some i =>
      obtain ⟨low,eq⟩ := live bound sel
      have enter : Current v r s (at_ r i) := eq ▸ ready
      obtain ⟨_,out,done,pos,changed⟩ := Advance.worker (pol:=pol) (m:=m) w.next_ g s enter low (reg 0)
      have next_ : Current v r out (past r i) := Current.transfer pos changed.toSame
      have here : Prepared v r out k := ⟨bound,by simpa [after,sel] using next_⟩
      have inc_ : (v.slot i).toUInt64 + 1 = (handleAt v r k).toUInt64 := by simp [handleAt,sel,handle]
      refine At.call w.step (w.body.site 2) (fun b => ((b.set 4 out.path.slot).set 5 (reg out.used)).set 6 (reg (v.slot i)))
        done rfl (by exact Nat.le_refl 5) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
      refine At.compute (w.body.site 3) 3 inc_ rfl (At.jump (w.body.site 4) ?_)
      exact At.rebase (pack w v s here changed.toSame) rfl
  obtain ⟨n,_,_,_,proof,out,rfl,rfl,rfl,post⟩ := ran
  exact ⟨n,out,proof,post⟩

end Side

end Traversal

end ViveProofs.Libraries.BTree
