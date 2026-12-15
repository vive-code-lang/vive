-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Finish.Code
import ViveProofs.Libraries.BTree.Range.Receipts

namespace ViveProofs.Libraries.BTree.Retain.Finish

open Vive.Core Reference Library IndexedSort Traversal
open Resident.Stable (Indices)
open Resident.Stable.Scratch (retire)

def stored (v : Arena) (t : Tape) (s : Bank) :=
  Records.scatter ((s.set 0 none).set 5 t.path.slot) 1 [12,13,14,15,16,17,18,19] (Entry.Replace.original v)

theorem close (g : Layout p q) (t : Tape) (v : Arena)
    (done : P true #[none,some v.object] (retire t.path m)) :
    Runs p pol q m P 15 (stored v t) := by
  intro s
  have read : liveAt (packed 20 (stored v t s)) 5 = .ok (Mutable.Cursor.path t) := rfl
  refine At.advance (g.body.site 15) (ok:=true) (after:=retire t.path m) (t:=(stored v t s).set 5 none) ?_ ?_
  · simp [runOp,read,Mutable.Cursor.path,release,retire,Indices.size,bind,pure,Except.bind,Except.pure,
      packed_set,-Array.set!_eq_setIfInBounds]
  refine Records.pack (g.body.site 16) (Entry.Replace.original v) rfl ?_
  exact At.finish (g.body.site 17) #[none,some v.object] rfl done

private theorem fields (v : Arena) (f : Choice) (space : v.cells.size ≤ v.links.size)
    (w : Indices) (root top : UInt64) :
    let u := scan v f v.n
    (source v f space).args w root top = #[w.slot,u.links.slot,word u.head,reg u.n,reg 0,word root,word top] := by
  unfold Repack.Source.args
  change #[_,_,word (Repack.previous (survivors v f) (survivors v f).n).toUInt64,
    reg (survivors v f).n,_,_,_] = _
  rw [head v f space,survivors_count]
  rfl

theorem rebuild (g : Layout p q) (t : Tape) (v : Arena) (f : Choice) (space : v.cells.size ≤ v.links.size)
    (room : 40+5*(survivors v f).n ≤ v.nodes.size)
    (done : ∀ out stop h, (b : Repack.Built (survivors v f) v.nodes 20 40 0 (survivors v f).n h out stop) →
      P true #[none,some (rebuilt v f out stop b.size).object] (retire t.path m)) :
    Runs p pol q m P 11 (opened (scan v f v.n) v t) := by
  let u := scan v f v.n
  obtain ⟨_,_,_,mem,ran,h,out,stop,rfl,rfl,untouched,_,built⟩ :=
    Repack.worker (p:=p) (pol:=pol) (m:=m) g.repack (source v f space) v.nodes v.root.toUInt64 v.topNode room v.words
  subst mem
  rw [fields,fields] at ran
  let dst := rebuilt v f out stop built.size
  intro s
  refine At.write (g.body.site 11) 10 u.n.toUInt64 rfl ?_
  refine At.write (g.body.site 12) 11 0 rfl ?_
  refine At.call g.build (g.body.site 13) (fun z => ((z.set 12 out.slot).put 15 20).set 16 (reg stop))
    ran rfl (Resident.restore_three rfl) ?_
  refine At.write (g.body.site 14) 17 0 rfl ?_
  have data : dst.entries = .indexed u.n u.cells := by
    change (survivors v f).entries = _
    unfold Store.entries
    rw [survivors_count]
    rfl
  refine At.rebase (close g t dst (done out stop h built)) ?_
  unfold stored Entry.Replace.original
  rw [data]
  rfl

end ViveProofs.Libraries.BTree.Retain.Finish
