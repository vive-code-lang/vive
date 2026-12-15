-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Open
import ViveProofs.Libraries.BTree.Traversal.Advance.Current

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain

open Traversal

namespace Read

def code (advance : String) : List Instr :=
  [.step (.unpack 0 [3,4,5]) 1 1,
   .step (.unpack 3 [6,7,8,9]) 2 2,
   .step (.borrow 10 6 ⟨false,[0]⟩) 3 3,
   .step (.call advance [] [10,7,8,9,2] []) 11 12,
   .step (.pack 3 [6,7,8,9]) 5 5,
   .step (.pack 0 [3,4,5]) 6 6,
   .step (.pack 1 [0,2]) 7 7,.ret true,
   .step (.pack 3 [6,7,8,9]) 9 9,
   .step (.pack 0 [3,4,5]) 10 10,.ret false,
   .step (.endLoans [10]) 4 4,
   .step (.endLoans [10]) 8 8]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 9 (Advance.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 3 code 9 (Advance.inspect p)

def args (u : State) (v : Arena) (s : Tape) (rank : Option Nat) :=
  Owned.args (u.image v s) (rank.map (u.read v s))

def post (u : State) (v : Arena) (s : Tape) (k : Nat) (m : Memory) :=
  Mutable.Cursor.stepPost (fun a _ => args u a) v 0 s k m

theorem worker (g : Layout p q) (u : State) (ready : Current v 0 s k) :
    Produces p pol (Machine.frame q (args u v s none)) m (post u v s k m) := by
  obtain ⟨_,t,ran,advanced,kept,stable⟩ := Advance.current (pol:=pol) (m:=m) g.inner ready
  refine Produces.start g.body (n:=11) (s:=Bank.empty.set 0 (some (u.image v s))) ?_ rfl
  refine Records.unpack (g.body.site 0) (u.parts v s) rfl ?_
  refine Records.unpack (g.body.site 1) (Mutable.Cursor.fields (u.map v) 0 s) rfl ?_
  refine At.borrow (g.body.site 2) v.table rfl ?_
  cases sel : visit v 0 k with
  | none =>
    have eq := stable sel
    subst t
    rw [sel] at ran
    refine At.call g.target (g.body.site 3) id ran rfl (restore_keep rfl) ?_
    refine At.clear (g.body.site 12) 10 rfl ?_
    refine Records.pack (g.body.site 8) (Mutable.Cursor.fields (u.map v) 0 s) rfl ?_
    refine Records.pack (g.body.site 9) (u.parts v s) rfl ?_
    exact At.finish (g.body.site 10) (args u v s none) rfl ⟨s,by rw [sel];rfl,by rw [sel],rfl,advanced,kept,stable⟩
  | some i =>
    rw [sel] at ran
    refine At.call g.target (g.body.site 3) (fun b => ((b.set 7 t.path.slot).set 8 (reg t.used)).set 2 (reg (v.slot i)))
      ran rfl (Resident.restore_three rfl) ?_
    refine At.clear (g.body.site 11) 10 rfl ?_
    refine Records.pack (g.body.site 4) (Mutable.Cursor.fields (u.map v) 0 t) rfl ?_
    refine Records.pack (g.body.site 5) (u.parts v t) rfl ?_
    refine Records.pack (g.body.site 6) (u.position v t i) rfl ?_
    exact At.finish (g.body.site 7) (args u v t (some i)) rfl ⟨t,by rw [sel];rfl,by rw [sel],rfl,advanced,kept,stable⟩

namespace Set

abbrev Layout (p : Checked) (q : CheckedProc) := Owned.Layout p q (Read.Layout p)
def inspect (p : Checked) (q : CheckedProc) := Owned.inspect p q (Read.inspect p)

def args (u : State) (v : Arena) (s : Tape) (rank : Option Nat) :=
  Owned.args (Owned.wrap (u.image v s)) (rank.map fun i => Owned.wrap (u.read v s i))

def post (u : State) (v : Arena) (s : Tape) (k : Nat) (m : Memory) :=
  Mutable.Cursor.stepPost (fun a _ => args u a) v 0 s k m

theorem worker (g : Layout p q) (u : State) (ready : Current v 0 s k) :
    Produces p pol (Machine.frame q (args u v s none)) m (post u v s k m) := by
  obtain ⟨_,_,_,_,ran,t,rfl,rfl,rfl,advanced,kept,stable⟩ := Read.worker (pol:=pol) (m:=m) g.inner u ready
  cases sel : visit v 0 k with
  | none =>
    have eq := stable sel
    subst t
    rw [sel] at ran
    obtain ⟨n,done⟩ := Owned.lift g.target g.body (u.image v s) none ran
    exact ⟨n,_,_,_,done,s,by rw [sel];rfl,by rw [sel];rfl,rfl,advanced,kept,stable⟩
  | some i =>
    rw [sel] at ran
    obtain ⟨n,done⟩ := Owned.lift g.target g.body (u.image v s) (some (u.read v t i)) ran
    exact ⟨n,_,_,_,done,t,by rw [sel];rfl,by rw [sel];rfl,rfl,advanced,kept,stable⟩

end Set

end Read

end Retain

end ViveProofs.Libraries.BTree
