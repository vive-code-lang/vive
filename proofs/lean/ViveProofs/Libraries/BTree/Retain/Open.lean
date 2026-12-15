-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Projection.Owned
import ViveProofs.Libraries.BTree.Retain.State

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain.Open

open Traversal Mutable.Cursor

def code (start : String) : List Instr :=
  [.step (.call start [] [0,2] []) 1 5,
   .step (.set 3 (.lit 0)) 2 2,.step (.set 4 (.lit 0)) 3 3,
   .step (.pack 1 [2,3,4]) 4 4,.ret true,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 3 (fun t => Mutable.Cursor.Start.Layout p t 0)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 0 code 3 (fun t => Mutable.Cursor.Start.inspect p t 0)

def args (v : Arena) (t : Option Tape) := Owned.args v.object (t.map ((State.init v).image v))

theorem worker (g : Layout p q) (tree : Shape v z) :
    Produces p pol (Machine.frame q (args v none)) m (openPost (args v) v 0 0 pol z m) := by
  obtain ⟨_,_,_,_,ran,out,rfl,rfl,ready⟩ := Mutable.Cursor.Start.worker (pol:=pol) (m:=m) g.inner tree
  refine Produces.start g.body (n:=5) (s:=Bank.empty.set 0 (some v.object)) ?_ rfl
  cases out with
  | none =>
    refine At.call g.target (g.body.site 0) id ran rfl (restore_keep rfl) ?_
    exact At.finish (g.body.site 5) (args v none) rfl ⟨none,rfl,rfl,ready⟩
  | some t =>
    refine At.call g.target (g.body.site 0) (fun u => (u.set 0 none).set 2 (some (image v 0 t)))
      ran rfl (restore_pair rfl) ?_
    refine At.set (g.body.site 1) 0 rfl ?_
    refine At.set (g.body.site 2) 0 rfl ?_
    refine Records.pack (g.body.site 3) ((State.init v).parts v t) rfl ?_
    exact At.finish (g.body.site 4) (args v t) rfl ⟨some t,rfl,rfl,ready⟩

namespace Set

abbrev Layout (p : Checked) (q : CheckedProc) := Owned.Layout p q (Open.Layout p)
def inspect (p : Checked) (q : CheckedProc) := Owned.inspect p q (Open.inspect p)

def args (v : Arena) (t : Option Tape) := Owned.args (Owned.wrap v.object) (t.map fun s => Owned.wrap ((State.init v).image v s))

theorem worker (g : Layout p q) (tree : Shape v z) :
    Produces p pol (Machine.frame q (args v none)) m (openPost (args v) v 0 0 pol z m) := by
  obtain ⟨_,_,_,_,ran,out,rfl,rfl,ready⟩ := Open.worker (pol:=pol) (m:=m) g.inner tree
  cases out with
  | none =>
    obtain ⟨n,done⟩ := Owned.lift g.target g.body v.object none ran
    exact ⟨n,_,_,_,done,none,rfl,rfl,ready⟩
  | some t =>
    obtain ⟨n,done⟩ := Owned.lift g.target g.body v.object (some ((State.init v).image v t)) ran
    exact ⟨n,_,_,_,done,some t,rfl,rfl,ready⟩

end Set

end Retain.Open

end ViveProofs.Libraries.BTree
