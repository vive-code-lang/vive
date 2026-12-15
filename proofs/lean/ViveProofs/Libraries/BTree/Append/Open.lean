-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Finish

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort
open Relations (Trees)

def receiving (t : Trees) (res : Arena) (s : Bank) : Bank
  | 0 => some t.a.object
  | 1 => some t.b.object
  | 9 => some res.object
  | 10 | 11 | 24 | 25 => none
  | 37 => word 0
  | i => s i

private theorem original (a : Side v 0) (eq : a.cells = v.cells) :
    a.fields = [v.table,v.entries,.owner a.tape.path.id_ a.tape.path.table,.word v.root.toUInt64,
      .word (Into.split v).toUInt64,.word a.tape.used.toUInt64,.word (Into.split v).toUInt64] := by
  unfold Side.fields Side.cursor Into.Step.fields Into.value
  rw [eq]
  rfl

theorem openBoth {t : Trees} (g : Layout p q t.a.projection) (fit : Room t) (z : Buffer t start)
    (more : ∀ a : Side t.a 0, ∀ b : Side t.b 0, Runs p pol q m P 29 (bank z.base z.dense a b none none)) :
    Runs p pol q m P 16 (receiving t z.base) := by
  obtain ⟨_,left⟩ := Into.Open.worker (p:=p) (pol:=pol) (m:=m) g.iterate t.a fit.left.path
  obtain ⟨_,right⟩ := Into.Open.worker (p:=p) (pol:=pol) (m:=m) g.iterate t.b fit.right.path
  obtain ⟨_,a,ac,ar⟩ := Side.start (pol:=pol) (m:=m) g.prepare fit.left
  obtain ⟨_,b,bc,br⟩ := Side.start (pol:=pol) (m:=m) g.prepare fit.right
  intro s
  refine At.call g.open_ (g.body.site 16)
    (fun u => (u.set 0 none).set 10 (some (Into.value t.a (Into.begin_ t.a) (Into.whole t.a))))
    left rfl (restore_pair rfl) ?_
  refine Records.unpack (g.body.site 17) (Into.Step.fields t.a (Into.begin_ t.a) (Into.whole t.a)) rfl ?_
  refine At.call g.open_ (g.body.site 18)
    (fun u => (u.set 1 none).set 11 (some (Into.value t.b (Into.begin_ t.b) (Into.whole t.b))))
    right rfl (restore_pair rfl) ?_
  refine Records.unpack (g.body.site 19) (Into.Step.fields t.b (Into.begin_ t.b) (Into.whole t.b)) rfl ?_
  refine Records.unpack (g.body.site 20) (Entry.Replace.original z.base) rfl ?_
  refine At.borrow (g.body.site 21) t.a.table rfl ?_
  refine At.write (g.body.site 22) 21 t.a.root.toUInt64 rfl ?_
  refine At.call g.spine (g.body.site 23) (fun u => (u.set 32 a.tape.path.slot).set 35 (reg a.tape.used))
    ar rfl (restore_pair rfl) ?_
  refine At.clear (g.body.site 92) 20 rfl ?_
  refine At.borrow (g.body.site 25) t.b.table rfl ?_
  refine At.write (g.body.site 26) 23 t.b.root.toUInt64 rfl ?_
  refine At.call g.spine (g.body.site 27) (fun u => (u.set 40 b.tape.path.slot).set 43 (reg b.tape.used))
    br rfl (restore_pair rfl) ?_
  refine At.clear (g.body.site 94) 22 rfl ?_
  refine At.rebase (more a b) ?_
  unfold bank side
  rw [original a ac,original b bc]
  rfl

end ViveProofs.Libraries.BTree.Append
