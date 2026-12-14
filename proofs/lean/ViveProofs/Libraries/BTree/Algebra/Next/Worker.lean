-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Next.Search
import ViveProofs.Libraries.BTree.Algebra.Next.Drain
import ViveProofs.Libraries.BTree.Algebra.Next.Single
import ViveProofs.Libraries.BTree.Algebra.Next.Select

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Next

private theorem stop (g : Layout p q pr) (ok : P false (args t c none) m) (s : Bank) :
    At p pol q 14 19 m (bank t c none s) P := by
  refine Records.pack (g.body.site 19) (fields t c) rfl ?_
  exact At.finish (g.body.site 20) (args t c none) rfl ok

theorem step (t : Trees) (g : Layout p q t.a.projection) (c : State) (ok : Good t c) :
    PC p q pol m t c (entry c.mode) s := by
  rcases c with ⟨tag,⟨i,a,n⟩,⟨j,b,z⟩⟩
  have ha : Prepared t.a 0 a i := ok.ca.1
  have hb : Prepared t.b 0 b j := ok.cb.1
  have left : tag.leftOn → n = count_ t.a i := ok.left
  have right : tag.rightOn → z = count_ t.b j := ok.right
  cases tag with
  | merge k =>
    have l := left rfl
    have r := right rfl
    subst n z
    exact merge t g k ha hb
  | probe w =>
    have l := left rfl
    subst n
    exact probeL t g w ok
  | right =>
    have r := right rfl
    subst z
    exact probeR t g ok
  | done =>
    refine stop g ?_ s
    exact ⟨_,none,rfl,rfl,rfl,ok,State.refl _,⟨rfl,rfl⟩,fun _=>rfl⟩
  | edge last =>
    exact edge t g last ok
  | drain =>
    have l := left rfl
    subst n
    exact all t g ok
  | skip last =>
    have l := left rfl
    subst n
    cases last
    · exact omitFirst t g ok
    · exact omitLast t g ok

private theorem enter (t : Trees) (g : Layout p q pr) (c : State)
    (go : ∀ s, At p pol q 14 (entry c.mode) m (bank t c none s) P) :
    Produces p pol (Machine.frame q (args t c none)) m P := by
  let src := ((Bank.empty.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (some (c.value t))
  refine Produces.start g.body (n:=14) (s:=src) ?_ rfl
  refine At.set (g.body.site 0) 1 rfl ?_
  refine Records.unpack (g.body.site 1) (fields t c) rfl ?_
  refine At.set (g.body.site 2) c.mode.word rfl ?_
  exact At.rebase (fun u => choose t g c (go u)) rfl

theorem worker (t : Trees) (g : Layout p q t.a.projection) (ok : Good t c) :
    ∃ cost d out, Returns p pol cost (Machine.frame q (args t c none)) m out.isSome (args t d out) m ∧ Update t c d out := by
  have proof := enter t g c (fun s => step (pol:=pol) (m:=m) (s:=s) t g c ok)
  obtain ⟨n,_,_,_,ran,d,o,rfl,rfl,rfl,h⟩ := proof
  exact ⟨n,d,o,ran,h⟩

theorem done (t : Trees) (g : Layout p q pr) (a b : Arm) :
    let c := State.mk .done a b
    ∃ cost, Returns p pol cost (Machine.frame q (args t c none)) m false (args t c none) m := by
  let d := State.mk .done a b
  apply Produces.returns
  exact enter t g d (stop g ⟨rfl,rfl,rfl⟩)

end Next

end Algebra

end ViveProofs.Libraries.BTree
