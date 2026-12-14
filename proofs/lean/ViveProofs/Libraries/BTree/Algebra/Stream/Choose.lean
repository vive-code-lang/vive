-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Stream.Move

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Stream

open Relations.Merge (test)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {t : Trees} {k : Kind} {i j : Nat} {a b : Tape} {s : Bank}
  (g : Layout p q t.a.projection) (ca : Prepared t.a 0 a i) (cb : Prepared t.b 0 b j)
  (f : Follow p q pol m t k i j)
include g ca cb f

private theorem left (lo : i < t.a.n) (why : t.tieRank i j 0 ∨ t.b.n ≤ j) :
    PC p q pol m t k i j a b 3 (some 0) s := by
  have next_ := leftMove (h:=some 0) (s:=s) g (g.body.site 6) (g.body.site 7) lo (f.1 lo)
    ⟨Algebra.less lo why,k.left lo⟩ ca cb
  have fits : count_ t.b j < UInt64.size := Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.b.fit
  cases k <;> first
  | exact test (g.body.site 3) false rfl (At.jump (g.body.site 8) next_)
  | refine test (g.body.site 3) true rfl (testZero (g.body.site 4) fits rfl ?_ (fun _ => next_))
    intro empty_
    have hi : t.b.n ≤ j := by unfold count_ at empty_; omega
    exact end_ (g.body.site 5) ca cb (endRight (k:=.intersection) rfl hi) rfl

private theorem right (hi : j < t.b.n) (why : t.tieRank i j 2 ∨ t.a.n ≤ i) :
    PC p q pol m t k i j a b 15 (some 2) s := by
  have next_ := rightMove (h:=some 2) (s:=s) g hi (f.2.1 hi) ⟨Algebra.more hi why,k.right hi⟩ ca cb
  have fits : count_ t.a i < UInt64.size := Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.a.fit
  cases k <;> first
  | exact test (g.body.site 15) true rfl next_
  | exact test (g.body.site 15) false rfl (test (g.body.site 16) true rfl next_)
  | refine test (g.body.site 15) false rfl (test (g.body.site 16) false rfl ?_)
    refine testZero (g.body.site 19) fits rfl ?_ (fun _ => next_)
    intro empty_
    have lo : t.a.n ≤ i := by unfold count_ at empty_; omega
    first
    | exact end_ (g.body.site 20) ca cb (endLeft (k:=.intersection) rfl lo) rfl
    | exact end_ (g.body.site 20) ca cb (endLeft (k:=.difference) rfl lo) (by simp [pending,Kind.bounds,count_];omega)

theorem choose (r : Head.Result) (ok : r.valid t i j) :
    PC p q pol m t k i j a b (if r != .empty then 2 else 5) r.word s := by
  cases r with
  | empty =>
    obtain ⟨l,r⟩ := ok
    exact end_ (g.body.site 5) ca cb (endBoth l r) (by cases k <;> simp [pending,Kind.bounds,count_] <;> omega)
  | left => exact test (g.body.site 2) true rfl (left g ca cb f ok.1 ok.2)
  | same =>
    refine test (g.body.site 2) false rfl (test (g.body.site 9) true rfl ?_)
    exact equalMove g ca cb ok.1 ok.2.1 ok.2.2 (f.2.2 ok.1 ok.2.1)
  | right =>
    refine test (g.body.site 2) false rfl (test (g.body.site 9) false rfl ?_)
    exact right g ca cb f ok.1 ok.2

end Stream

end Algebra

end ViveProofs.Libraries.BTree
