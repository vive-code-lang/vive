-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Map.Code

namespace ViveProofs.Libraries.BTree.Insert.Map

open Vive.Core Reference Library IndexedSort
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena}

theorem fill (g : Layout p q v.projection op) (val : Value) (state : Available v)
    (h : Selection (v:=v) x pol m u (some (.leaf a i)) after) :
    ∃ n out, Returns p pol n (Machine.frame g.add.proc (Leaf.args u a i (some x.needle) (some val))) after
      true (Leaf.args out a i none none) after ∧ Outcome x val pol m op .added out after := by
  have plan := Leaf.plan g.search.pick state h
  obtain ⟨_,_,_,_,ran,z,rfl,rfl,rfl,done⟩ := Leaf.worker (pol:=pol) (m:=after) (val:=val) g.leaf plan
  exact ⟨_,z,ran,.added h done⟩

theorem strict (g : Layout p q v.projection .strict) (x : Entry.Needle v) (val : Value) (state : Available v) :
    Produces p pol (Machine.frame q (input .strict v x.needle val)) m (post .strict x val pol m) := by
  obtain ⟨_,_,_,after,ran,u,hit,rfl,rfl,site⟩ := Insert.worker (m:=m) (pol:=pol) g.search x state
  refine Produces.start g.body (n:=8) (s:=start x val) ?_ rfl
  refine At.borrow (g.body.site 0) x.needle rfl ?_
  refine At.call g.site (g.body.site 1) (search u 4 hit) ran rfl (restore_pair rfl) ?_
  cases hit with
  | none =>
    refine At.clear (g.body.site 10) 3 rfl ?_
    exact At.finish (g.body.site 7) (input .strict u x.needle val) rfl ⟨u,.denied,rfl,rfl,.denied site⟩
  | some pos =>
    refine At.clear (g.body.site 9) 3 rfl ?_
    cases pos with
    | leaf a i =>
      obtain ⟨_,out,write,done⟩ := fill g val state site
      refine Records.caseOf (g.body.site 2) [.word a.toUInt64,.word i.toUInt64] rfl ?_
      refine At.call g.add (g.body.site 4) (add out) write rfl (restore_three rfl) ?_
      refine At.jump (g.body.site 5) ?_
      exact At.finish (g.body.site 8) (output .strict .added out x.needle val) rfl ⟨out,.added,rfl,rfl,done⟩
    | resident slot =>
      obtain ⟨_,_,_,_,same⟩ := site.hit
      subst after
      refine At.test (g.body.site 2) false rfl ?_
      refine Records.caseOf (g.body.site 3) [.word slot.toUInt64] rfl ?_
      refine Into.dispose (g.body.site 6) (.word slot.toUInt64) rfl ?_
      rw [release]
      exact At.finish (g.body.site 7) (output .strict .duplicate u x.needle val) rfl ⟨u,.duplicate,rfl,rfl,.keep site⟩

theorem absent (g : Layout p q v.projection .absent) (x : Entry.Needle v) (val : Value) (state : Available v) :
    Produces p pol (Machine.frame q (input .absent v x.needle val)) m (post .absent x val pol m) := by
  obtain ⟨_,_,_,after,ran,u,hit,rfl,rfl,site⟩ := Insert.worker (m:=m) (pol:=pol) g.search x state
  refine Produces.start g.body (n:=9) (s:=start x val) ?_ rfl
  refine At.borrow (g.body.site 0) x.needle rfl ?_
  refine At.call g.site (g.body.site 1) (search u 5 hit) ran rfl (restore_pair rfl) ?_
  cases hit with
  | none =>
    refine At.clear (g.body.site 14) 4 rfl ?_
    exact At.finish (g.body.site 12) (input .absent u x.needle val) rfl ⟨u,.denied,rfl,rfl,.denied site⟩
  | some pos =>
    refine At.clear (g.body.site 13) 4 rfl ?_
    cases pos with
    | leaf a i =>
      obtain ⟨_,out,write,done⟩ := fill g val state site
      refine Records.caseOf (g.body.site 2) [.word a.toUInt64,.word i.toUInt64] rfl ?_
      refine At.call g.add (g.body.site 4) (add out) write rfl (restore_three rfl) ?_
      refine At.set (g.body.site 5) 1 rfl ?_
      exact At.finish (g.body.site 6) (output .absent .added out x.needle val) rfl ⟨out,.added,rfl,rfl,done⟩
    | resident slot =>
      obtain ⟨_,_,_,_,same⟩ := site.hit
      subst after
      refine At.test (g.body.site 2) false rfl ?_
      refine Records.caseOf (g.body.site 3) [.word slot.toUInt64] rfl ?_
      refine Into.dispose (g.body.site 7) (.word slot.toUInt64) rfl ?_
      rw [release]
      refine Into.dispose (g.body.site 8) val rfl ?_
      refine Into.dispose (g.body.site 9) x.needle rfl ?_
      refine At.set (g.body.site 10) 0 rfl ?_
      exact At.finish (g.body.site 11) (output .absent .duplicate u x.needle val) rfl ⟨u,.duplicate,rfl,rfl,.discard site⟩

end ViveProofs.Libraries.BTree.Insert.Map
