-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Stream.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Stream

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {t : Trees} {k : Kind} {i j : Nat} {a b : Tape} {h : Option UInt64} {s : Bank}

theorem leftMove (g : Layout p q plan)
    (advance : q.code[pc]? = some (.step (.call g.skip.name [] [0,2,5] []) y 5))
    (back : q.code[y]? = some (.jump 0)) (l : i < t.a.n) (next : resume p q pol m t k (i+1) j)
    (step : move src (pending t k (i+1) j) t (t.a.key i) emit) (ca : Prepared t.a 0 a i) (cb : Prepared t.b 0 b j) :
    At p pol q 9 (if emit then 23 else pc) m (use t k i j a b h s) (post t k src a b m) := by
  cases emit
  · obtain ⟨_,u,ran,next_,same⟩ := Side.Skip.worker (m:=m) (pol:=pol) g.skipJob ca l
    refine At.call g.skip advance (fun v => (v.set 2 (Side.own t.a (i+1) u)).set 5 (reg (count_ t.a (i+1)))) ran rfl
      (restore_pair rfl) (At.jump back ?_)
    refine At.weaken (At.rebase (next u b next_ cb h) rfl) ?_
    exact fun _ _ _ res => Stream.skip step res same (.refl _)
  · obtain ⟨_,u,ran,next_,same⟩ := Side.Take.worker (m:=m) (pol:=pol) g.takeJob ca l
    let out := Origin.left i
    refine At.call g.take (g.body.site 23) (fun v => ((v.set 2 (Side.own t.a (i+1) u)).set 5 (reg (count_ t.a (i+1)))).set 7 (output t (some out))) ran rfl
      (Resident.restore_three rfl) ?_
    exact At.finish (g.body.site 24) (args t k (i+1) j u b (some out)) rfl
      ⟨_,_,_,_,some out,rfl,rfl,rfl,next_,cb,same,.refl _,l,step⟩

theorem rightMove (g : Layout p q plan) (l : j < t.b.n) (next : resume p q pol m t k i (j+1))
    (step : move src (pending t k i (j+1)) t (t.b.key j) emit) (ca : Prepared t.a 0 a i) (cb : Prepared t.b 0 b j) :
    At p pol q 9 (if emit then 17 else 21) m (use t k i j a b h s) (post t k src a b m) := by
  cases emit
  · obtain ⟨_,u,ran,next_,same⟩ := Side.Skip.worker (m:=m) (pol:=pol) g.skipJob cb l
    refine At.call g.skip (g.body.site 21) (fun v => (v.set 3 (Side.own t.b (j+1) u)).set 6 (reg (count_ t.b (j+1)))) ran rfl
      (restore_pair rfl) (At.jump (g.body.site 22) ?_)
    refine At.weaken (At.rebase (next a u ca next_ h) rfl) ?_
    exact fun _ _ _ res => Stream.skip step res (.refl _) same
  · obtain ⟨_,u,ran,next_,same⟩ := Side.Take.worker (m:=m) (pol:=pol) g.takeJob cb l
    let out := Origin.right j
    refine At.call g.take (g.body.site 17) (fun v => ((v.set 3 (Side.own t.b (j+1) u)).set 6 (reg (count_ t.b (j+1)))).set 7 (output t (some out))) ran rfl
      (Resident.restore_three rfl) ?_
    exact At.finish (g.body.site 18) (args t k i (j+1) a u (some out)) rfl
      ⟨_,_,_,_,some out,rfl,rfl,rfl,ca,next_,.refl _,same,l,step⟩

theorem equalMove (g : Layout p q plan) (ca : Prepared t.a 0 a i) (cb : Prepared t.b 0 b j)
    (l : i < t.a.n) (r : j < t.b.n) (cmp : t.tieRank i j 1) (next : resume p q pol m t k (i+1) (j+1)) :
    PC p q pol m t k i j a b 10 h s := by
  let src := pending t k i j
  have step : move src (pending t k (i+1) (j+1)) t (t.a.key i) (k.admit true true) :=
    ⟨Algebra.both l r cmp,k.both l r⟩
  obtain ⟨_,u,ran,next_,same⟩ := Side.Skip.worker (m:=m) (pol:=pol) g.skipJob cb r
  refine At.call g.skip (g.body.site 10) (fun z => (z.set 3 (Side.own t.b (j+1) u)).set 6 (reg (count_ t.b (j+1)))) ran rfl
    (restore_pair rfl) ?_
  have more (z : Bank) : At p pol q 9 11 m (use t k i (j+1) a u h z) (post t k src a b m) := by
    have go := leftMove (h:=h) (s:=z) g (g.body.site 12) (g.body.site 13) l next step ca next_
    refine Relations.Merge.test (g.body.site 11) (!(k.admit true true)) (by cases k <;> rfl) ?_
    refine At.weaken (P:=post t k src a u m) ?_ (fun _ _ _ => sideR same)
    cases k <;> first | exact go | exact At.jump (g.body.site 14) go
  exact At.rebase more rfl

end Stream

end Algebra

end ViveProofs.Libraries.BTree
