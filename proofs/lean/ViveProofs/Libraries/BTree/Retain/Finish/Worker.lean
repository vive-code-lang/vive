-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Finish.Suffix
import ViveProofs.Libraries.BTree.Retain.Finish.Rebuild
import ViveProofs.Libraries.BTree.Retain.Step
import ViveProofs.Libraries.BTree.Vacancy.Words

namespace ViveProofs.Libraries.BTree.Retain.Finish

open Vive.Core Reference Library IndexedSort Traversal
open Resident.Stable.Scratch (retire)

/-- Only a removal needs spare link and node capacity on finish. -/
def Enough (v : Arena) (f : Choice) (k : Nat) :=
  (scan v f k).removed ≠ 0 → v.cells.size ≤ v.links.size ∧ 40+5*(scan v f k).n ≤ v.nodes.size

theorem Enough.of_reserve (v : Arena) (low : k ≤ v.n) (links : v.cells.size ≤ v.links.size)
    (nodes : Vacancy.Words.words v.cells.size ≤ v.nodes.size) : Enough v f k := by
  intro removed
  have len := v.length
  have nonempty : v.cells.size ≠ 0 := by
    intro empty
    have : k=0 := by omega
    subst k
    exact removed rfl
  have count := (Prefix.scanned v f low).count
  have kept_ := (Selection.exact_ f k).count
  unfold Vacancy.Words.words Vacancy.Words.regions at nodes
  rw [if_neg nonempty] at nodes
  exact ⟨links,by omega⟩

def args (set : Bool) (v : Arena) (f : Choice) (k : Nat) (s : Tape) :=
  #[some (box set ((scan v f k).image v s)),none]

def post (set : Bool) (v : Arena) (f : Choice) (k : Nat) (s : Tape) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok=true ∧ vals = #[none,some (box set out.object)] ∧
    mem=retire s.path m ∧ Outcome v f k out ∧ Valid out

theorem worker (g : Layout p q) (tree : Valid v) (pos : Current v 0 t k) (space : Enough v f k) :
    Produces p pol (Machine.frame q (args false v f k t)) m (post false v f k t m) := by
  let u := scan v f k
  have low : k ≤ v.n := pos.stack.bound
  refine Produces.start g.body (n:=20) (s:=Bank.empty.set 0 (some (u.image v t))) ?_
    (onlyInput (n:=2) (by decide) rfl 18)
  refine Records.unpack (g.body.site 0) (u.parts v t) rfl ?_
  refine Records.unpack (g.body.site 1) (Mutable.Cursor.fields (u.map v) 0 t) rfl ?_
  refine Records.unpack (g.body.site 2) (u.fields v) rfl ?_
  refine At.eq (g.body.site 3) u.removed rfl ?_ ?_
  · intro clean
    let dst := unchanged v f k
    have result : Outcome v f k dst := .kept clean
    have done : post false v f k t m true #[none,some dst.object] (retire t.path m) :=
      ⟨dst,rfl,rfl,rfl,result,result.valid tree low⟩
    have fields : Entry.Replace.original dst = u.fields v := Value.record.inj (unchanged_map v f low)
    refine At.rebase (close g t dst done) ?_
    unfold stored
    rw [fields]
    rfl
  intro removed
  obtain ⟨links,room⟩ := space removed
  let c := complete v f k
  have count := (survivors_count v c).trans (complete_same v f low (Nat.le_refl _)).1
  have fit : 40+5*(survivors v c).n ≤ v.nodes.size := by rw [count];exact room
  refine At.borrow (g.body.site 4) v.table rfl ?_
  refine At.rebase (suffix (f:=f) g pos links ?_) rfl
  intro s held
  refine rebuild g s v c links fit ?_
  intro out stop h built
  have result : Outcome v f k (rebuilt v c out stop built.size) := .built removed built
  have freed : retire s.path m = retire t.path m := by unfold retire; rw [held.id_,held.size]
  exact ⟨_,rfl,rfl,freed,result,result.valid tree low⟩

namespace Set

abbrev Layout (p : Checked) (q : CheckedProc) := Owned.Layout p q (Finish.Layout p)
def inspect (p : Checked) (q : CheckedProc) := Owned.inspect p q (Finish.inspect p)

theorem worker (g : Layout p q) (tree : Valid v) (pos : Current v 0 t k) (space : Enough v f k) :
    Produces p pol (Machine.frame q (args true v f k t)) m (post true v f k t m) := by
  obtain ⟨_,_,_,_,ran,out,rfl,rfl,rfl,proof,valid⟩ := Finish.worker (pol:=pol) (m:=m) g.inner tree pos space
  obtain ⟨n,done⟩ := Owned.lift g.target g.body ((scan v f k).image v t) (some out.object) ran
  exact ⟨n,_,_,_,done,out,rfl,rfl,rfl,proof,valid⟩

end Set

end ViveProofs.Libraries.BTree.Retain.Finish
