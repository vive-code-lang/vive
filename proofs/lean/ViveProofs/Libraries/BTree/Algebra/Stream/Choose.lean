-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Stream.Move

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Stream

open Relations.Merge (test)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {t : Trees} {k : Kind} {i j : Nat} {a b : Tape} {h : UInt64} {s : Bank}
  (g : Layout p q t.a.projection) (ca : Prepared t.a 0 a i) (cb : Prepared t.b 0 b j)
  (f : Follow p q pol m t k i j)
include g ca cb f

private theorem takeL (lo : i < t.a.n) (cmp : t.tieRank i j 0 ∨ t.b.n ≤ j) :
    PC p q pol m t k i j a b (if k.admit true false then 18 else 14) h s :=
  leftMove g lo (f.1 lo) ⟨Algebra.less lo cmp,k.left lo⟩ ca cb

private theorem takeR (hi : j < t.b.n) (cmp : t.tieRank i j 2 ∨ t.a.n ≤ i) :
    PC p q pol m t k i j a b (if k.admit false true then 20 else 16) h s :=
  rightMove g hi (f.2.1 hi) ⟨Algebra.more hi cmp,k.right hi⟩ ca cb

private theorem onlyL (lo : i < t.a.n) (hi : t.b.n ≤ j) : PC p q pol m t k i j a b 11 h s := by
  have next_ := takeL (s:=s) (h:=h) g ca cb f lo (.inr hi)
  cases k <;> first
  | exact test (g.body.site 11) false rfl next_
  | refine test (g.body.site 11) true rfl ?_
    exact end_ g ca cb (endRight (k:=.intersection) rfl hi) rfl

private theorem chooseR (hi : j < t.b.n) (cmp : t.tieRank i j 2) : PC p q pol m t k i j a b 9 h s := by
  have next_ := takeR (s:=s) (h:=h) g ca cb f hi (.inl cmp)
  cases k <;> first
  | exact test (g.body.site 9) true rfl next_
  | exact test (g.body.site 9) false rfl (test (g.body.site 10) true rfl next_)
  | exact test (g.body.site 9) false rfl (test (g.body.site 10) false rfl next_)

private theorem onlyR (lo : t.a.n ≤ i) (hi : j < t.b.n) : PC p q pol m t k i j a b 12 h s := by
  have next_ := takeR (s:=s) (h:=h) g ca cb f hi (.inr lo)
  cases k <;> first
  | exact test (g.body.site 12) true rfl next_
  | exact test (g.body.site 12) false rfl (test (g.body.site 13) true rfl next_)
  | refine test (g.body.site 12) false rfl (test (g.body.site 13) false rfl ?_)
    first
    | exact end_ g ca cb (endLeft (k:=.intersection) rfl lo) rfl
    | exact end_ g ca cb (endLeft (k:=.difference) rfl lo) (by simp [pending,Kind.bounds,count_];omega)

private theorem chooseL (lo : i < t.a.n) (cmp : t.tieRank i j 0) : PC p q pol m t k i j a b 8 h s := by
  have next_ := takeL (s:=s) (h:=h) g ca cb f lo (.inl cmp)
  cases k <;> first
  | exact test (g.body.site 8) false rfl next_
  | exact test (g.body.site 8) true rfl next_

theorem choose (r : Head.Result) (ok : r.valid t i j) :
    PC p q pol m t k i j a b (if r != .empty then 2 else 22) (r.word h) s := by
  cases r with
  | empty =>
    obtain ⟨l,r⟩ := ok
    exact end_ g ca cb (endBoth l r) (by cases k <;> simp [pending,Kind.bounds,count_] <;> omega)
  | less => exact test (g.body.site 2) true rfl (chooseL g ca cb f ok.1 ok.2.2)
  | same =>
    have step : PC p q pol m t k i j a b 6 1 s := equalMove g ca cb ok.1 ok.2.1 ok.2.2 (f.2.2 ok.1 ok.2.1)
    exact test (g.body.site 2) false rfl (test (g.body.site 3) true rfl (step))
  | more => exact test (g.body.site 2) false rfl (test (g.body.site 3) false rfl (test (g.body.site 4) true rfl (chooseR g ca cb f ok.2.1 ok.2.2)))
  | left => exact test (g.body.site 2) false rfl (test (g.body.site 3) false rfl (test (g.body.site 4) false rfl (test (g.body.site 5) true rfl (onlyL g ca cb f ok.1 ok.2))))
  | right => exact test (g.body.site 2) false rfl (test (g.body.site 3) false rfl (test (g.body.site 4) false rfl (test (g.body.site 5) false rfl (onlyR g ca cb f ok.1 ok.2))))

end Stream

end Algebra

end ViveProofs.Libraries.BTree
