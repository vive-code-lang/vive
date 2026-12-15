-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Map.Strict

namespace ViveProofs.Libraries.BTree.Insert.Map

open Vive.Core Reference Library IndexedSort
open Entry.Replace (original tree)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena}

private theorem exchange (live : i < v.n) (site : q.code[pc]?=some (.step (.exchangeField src pos 1 arg) y z))
    (held : readIndexed (packed n s) src = .ok (v.n,v.cells))
    (index : readArg (packed n s) pos = .ok (v.slot i).toUInt64)
    (item : liveAt (packed n s) arg = .ok val)
    (next : At p pol q n y m ((s.set src (some (tree v i live val).entries)).set arg (some (v.value i))) P) :
    At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ next
  simp [runOp,held,index,item,UInt64.toNat_ofNat_of_lt' (v.slot_fit live),v.resident i live,tree,
    Entry.Replace.updated,Entry.Replace.Keys.keep,Store.entries,bind,Except.bind,pure,Except.pure,packed_set,
    -Array.set!_eq_setIfInBounds]

theorem put (g : Layout p q v.projection .put) (x : Entry.Needle v) (val : Value) (state : Available v) :
    Produces p pol (Machine.frame q (input .put v x.needle val)) m (post .put x val pol m) := by
  obtain ⟨_,_,_,after,ran,u,hit,rfl,rfl,site⟩ := Insert.worker (m:=m) (pol:=pol) g.search x state
  refine Produces.start g.body (n:=16) (s:=start x val) ?_ rfl
  refine Records.unpack (g.body.site 0) (original v) rfl ?_
  refine At.borrow (g.body.site 1) x.needle rfl ?_
  refine Records.pack (g.body.site 2) (original v) rfl ?_
  refine At.call g.site (g.body.site 3) (search u 4 hit) ran rfl (restore_pair rfl) ?_
  cases hit with
  | none =>
    refine At.clear (g.body.site 22) 3 rfl ?_
    refine Records.unpack (g.body.site 5) (original u) rfl ?_
    refine Records.pack (g.body.site 19) (original u) rfl ?_
    exact At.finish (g.body.site 20) (input .put u x.needle val) rfl ⟨u,.denied,rfl,rfl,.denied site⟩
  | some pos =>
    refine At.clear (g.body.site 21) 3 rfl ?_
    refine Records.unpack (g.body.site 4) (original u) rfl ?_
    cases pos with
    | leaf a i =>
      obtain ⟨_,out,write,done⟩ := fill g val state site
      refine Records.caseOf (g.body.site 6) [.word a.toUInt64,.word i.toUInt64] rfl ?_
      refine Records.pack (g.body.site 8) (original u) rfl ?_
      refine At.call g.add (g.body.site 9) (add out) write rfl (restore_three rfl) ?_
      refine Records.unpack (g.body.site 10) (original out) rfl ?_
      refine At.jump (g.body.site 12) ?_
      refine Records.pack (g.body.site 17) (original out) rfl ?_
      exact At.finish (g.body.site 18) (output .put .added out x.needle val) rfl ⟨out,.added,rfl,rfl,done⟩
    | resident slot =>
      obtain ⟨i,yes,key,same,mem⟩ := site.hit
      subst after
      have at_ : slot=u.slot i := by rw [same];exact key
      have low : i<u.n := by rw [same];exact ((x.exact_ _).mp yes).1
      let out := tree u i low val
      rw [at_] at site ⊢
      refine At.test (g.body.site 6) false rfl ?_
      refine Records.caseOf (g.body.site 7) [.word (u.slot i).toUInt64] rfl ?_
      refine exchange (val:=val) low (g.body.site 13) rfl rfl rfl ?_
      refine Into.dispose (g.body.site 14) (u.value i) rfl ?_
      refine Into.dispose (g.body.site 15) x.needle rfl ?_
      refine At.jump (g.body.site 16) ?_
      refine Records.pack (g.body.site 17) (original out) rfl ?_
      exact At.finish (g.body.site 18) (output .put .duplicate out x.needle val) rfl ⟨out,.duplicate,rfl,rfl,.replace site yes low⟩

end ViveProofs.Libraries.BTree.Insert.Map
