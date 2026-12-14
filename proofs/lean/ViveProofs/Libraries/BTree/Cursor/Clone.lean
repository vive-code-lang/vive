-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Cursor.Replica
import ViveProofs.Libraries.BTree.Cursor.Next

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Cursor

open Traversal

namespace Clone

def code (side empty_ : String) : List Instr :=
  [.step (.unpack 1 [8, 9, 10]) 1 1,
   .step (.set 3 (.reg 9)) 2 2,
   .step (.cmp .eq (.reg 9) (.lit 0)) 3 6,
   .step (.call empty_ [] [0, 4] []) 4 12,
   .step (.move 4 2) 5 5,
   .jump 10,
   .step (.call side [] [8, 5] []) 7 12,
   .step (.set 6 (.reg 9)) 8 8,
   .step (.set 7 (.reg 10)) 9 9,
   .step (.pack 2 [5, 6, 7]) 10 10,
   .step (.pack 1 [8, 9, 10]) 11 11,
   .ret true,
   .step (.pack 1 [8, 9, 10]) 13 13,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  side : Target p
  nil_ : Target p
  body : Body q (code side.name nil_.name) 8
  copy : Body side.proc Replica.code 10
  empty_ : Empty.Layout p nil_.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let s ← target p q 6
  let t ← target p q 3
  return ⟨s,t,(← body? q (code s.name t.name) 8).down,(← body? s.proc Replica.code 10).down,← Empty.inspect p t.proc⟩

def copyDir (v : Arena) (r : UInt64) (k : Nat) := if (visit v r k).isSome then r else 0
def copyCut (v : Arena) (r : UInt64) (k : Nat) := if (visit v r k).isSome then k else v.n
def demand (v : Arena) (r : UInt64) (k : Nat) (s : Tape) := if (visit v r k).isSome then s.path.size else 0
def result (v : Arena) (r : UInt64) (k : Nat) (t : Option Tape) := t.map (image v (copyDir v r k) (copyCut v r k))

def Spec (v : Arena) (r : UInt64) (k : Nat) (s : Tape) (pol : RunPolicy) (m : Memory) (t : Option Tape) (after_ : Memory) :=
  Acquired v (copyDir v r k) (copyCut v r k) pol (demand v r k s) m t after_ ∧
    ((visit v r k).isSome → Copied s pol m t after_)

def answer (v : Arena) (r : UInt64) (k : Nat) (s : Tape) (pol : RunPolicy) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = out.isSome ∧ vals = args v r k s (result v r k out) ∧ Spec v r k s pol m out mem

theorem worker (g : Layout p q) (v : Arena) (r : UInt64) (k : Nat) (s : Tape) (ready : Prepared v r s k) :
    ∃ cost out mem, Returns p pol cost (Machine.frame q (args v r k s none)) m out.isSome
      (args v r k s (result v r k out)) mem ∧ Spec v r k s pol m out mem := by
  let a := state v r k s
  let parts := fun t : Tape => [t.value,Value.word (handleAt v r k).toUInt64,Value.word r]
  have ran : Produces p pol (Machine.frame q (args v r k s none)) m (answer v r k s pol m) := by
    refine Produces.start g.body (n:=11) (s:=a) ?_ rfl
    refine Records.unpack (g.body.site 0) (parts s) rfl ?_
    refine At.set (g.body.site 1) (handleAt v r k).toUInt64 rfl ?_
    refine testZero (g.body.site 2) (handle_ok (r:=r) ready.bound) rfl ?_ ?_
    · intro zero_
      have empty_ : visit v r k = none := by
        cases h_ : visit v r k with
        | none => rfl
        | some i => simp [handleAt,h_,handle] at zero_
      obtain ⟨_,make⟩ := Empty.worker (m:=m) (pol:=pol) g.empty_ v
      let val := some (image v 0 v.n (Empty.fresh_ m))
      refine At.call g.nil_ (g.body.site 3) (·.set 4 val) make rfl (restore_set rfl) ?_
      refine Resident.Stable.move (g.body.site 4) (val:=image v 0 v.n (Empty.fresh_ m)) rfl (At.jump (g.body.site 5) ?_)
      refine Records.pack (g.body.site 10) (parts s) rfl ?_
      refine At.finish (g.body.site 11) (args v r k s val) rfl ⟨some (Empty.fresh_ m),rfl,?_,?_⟩
      · simp [result,copyDir,copyCut,empty_,val]
      · simp [Spec,copyDir,copyCut,demand,empty_]
        exact Empty.available v 0
    · intro ne
      have live_ : (visit v r k).isSome := by
        cases h_ : visit v r k with
        | none => simp [handleAt,h_] at ne
        | some _ => rfl
      obtain ⟨_,out,mem,copy,ok⟩ := Replica.worker (p:=p) (m:=m) (pol:=pol) g.copy s ready.ready.stack.index.2 ready.ready.fits
      have post : Spec v r k s pol m out mem := by
        simp [Spec,copyDir,copyCut,demand,live_]
        exact ⟨ok.available ready,ok⟩
      refine At.call g.side (g.body.site 6) (·.set 5 (out.map Tape.value)) copy rfl
        (restore_set rfl) ?_
      cases out with
      | none =>
        refine Records.pack (g.body.site 12) (parts s) rfl ?_
        exact At.finish (g.body.site 13) (args v r k s none) rfl ⟨none,rfl,rfl,post⟩
      | some t =>
        let val := some (image v r k t)
        refine At.set (g.body.site 7) (handleAt v r k).toUInt64 rfl (At.set (g.body.site 8) r rfl ?_)
        refine Records.pack (g.body.site 9) (parts t) rfl ?_
        refine Records.pack (g.body.site 10) (parts s) rfl ?_
        refine At.finish (g.body.site 11) (args v r k s val) rfl ⟨some t,rfl,?_,post⟩
        simp [result,copyDir,copyCut,live_,val]
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,claim⟩ := ran
  exact ⟨cost,out,_,run_,claim⟩

end Clone

end Cursor

end ViveProofs.Libraries.BTree
