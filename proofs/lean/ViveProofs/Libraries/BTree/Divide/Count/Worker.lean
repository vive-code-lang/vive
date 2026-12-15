-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Count.Walk
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree.Divide.Count

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

private theorem start_ (g : Layout p q v.projection) (live : v.n≠0) (placed : Placed v t h) :
    Runs p pol q m x 7 (input x) := by
  obtain ⟨r,eq,b⟩ := placed.root.live.unpack
  have size := b.hdr.size
  have words := v.words
  have addr := placed.addr
  have slots : t.slots=r.slots := congrArg Part.slots eq
  have len : r.slots.length=v.n := by rw [←slots,placed.length]
  have off : v.root∉r.pages := by
    have nd := placed.root.distinct
    rw [eq] at nd
    rw [←addr]
    exact (List.nodup_cons.mp nd).1
  have go := walk (m:=m) (pol:=pol) (h:=h) g x (by omega) live r t.addr 0 false b
    (slots ▸ placed.keys) off (fun _=>⟨rfl,len⟩) ⟨Nat.zero_le _,by rw [Nat.zero_add,len];exact x.cut.1⟩
  rw [addr] at go
  intro s
  refine At.borrow (g.body.site 7) v.table rfl ?_
  refine At.borrow (g.body.site 8) v.entries rfl ?_
  refine At.write (g.body.site 9) 8 v.root.toUInt64 rfl ?_
  refine At.set (g.body.site 10) v.root.toUInt64 rfl ?_
  refine At.set (g.body.site 11) 0 rfl ?_
  refine At.set (g.body.site 12) 0 rfl ?_
  exact At.rebase go rfl

/-- Return the smaller side of the lower-bound partition. Equal
    lengths select the lower side except in the empty tree. -/
theorem worker (g : Layout p q v.projection) (x : Entry.Needle v) (tree : v.n≠0 → ∃ t h, Placed v t h) :
    ∃ n, Returns p pol n (Machine.frame q (args x)) m true (result x) m := by
  let b := (Bank.empty.set 0 (ref v.object)).set 1 (ref x.needle)
  have init := Traversal.initialSlots (n:=4) (args x) b rfl (by
    intro j lo;simp [b,Bank.empty,Bank.set,show 0≠j by omega,show 1≠j by omega]) 28
  apply Produces.returns
  refine Produces.start g.body (n:=32) (s:=b) ?_ init
  refine At.borrow (g.body.site 0) v.entries rfl ?_
  refine At.write (g.body.site 1) 4 v.n.toUInt64 rfl ?_
  refine Into.dispose (g.body.site 2) (.reference v.entries) rfl ?_
  rw [release]
  refine testZero (g.body.site 3) v.fit rfl ?_ ?_
  · intro zero
    have none_ : smaller x=0 := by simp [smaller,zero]
    have side : high x=true := by simp [high,zero]
    refine At.set (g.body.site 4) 0 rfl ?_
    refine At.set (g.body.site 5) 1 rfl ?_
    exact At.finish (g.body.site 6) (result x) (by unfold result;rw [none_,side];rfl) ⟨rfl,rfl,rfl⟩
  intro nz
  obtain ⟨_,_,placed⟩ := tree nz
  exact At.rebase (start_ g nz placed) rfl

end ViveProofs.Libraries.BTree.Divide.Count
