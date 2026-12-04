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

open Relations.Merge (test)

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
    cases w
    · exact probeL t g false ok
    · exact probeL t g true ok
  | right =>
    have r := right rfl
    subst z
    exact probeR t g ok
  | done =>
    exact finish g _ none ok (State.refl _) ⟨rfl,rfl⟩ s
  | edge last =>
    cases last
    · exact edge t g false ok
    · exact edge t g true ok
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

theorem worker (t : Trees) (g : Layout p q t.a.projection) (ok : Good t c) :
    ∃ cost d out, Returns p pol cost (Machine.frame q (args t c none)) m out.isSome (args t d out) m ∧ Update t c d out := by
  let src := ((Bank.empty.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (some (c.value t))
  have proof : Produces p pol (Machine.frame q (args t c none)) m (post t c m) := by
    refine Produces.start g.body (n:=10) (s:=src) ?_ rfl
    refine Records.unpack (g.body.site 0) (fields t c) rfl ?_
    exact choose t g c (step (s:=Bank.empty) t g c ok)
  obtain ⟨n,_,_,_,ran,d,o,rfl,rfl,rfl,h⟩ := proof
  exact ⟨n,d,o,ran,h⟩

theorem done (t : Trees) (g : Layout p q pr) (a b : Arm) :
    let c := State.mk .done a b
    ∃ cost, Returns p pol cost (Machine.frame q (args t c none)) m false (args t c none) m := by
  let d := State.mk .done a b
  let src := ((Bank.empty.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (some (d.value t))
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=10) (s:=src) ?_ rfl
  refine Records.unpack (g.body.site 0) (fields t d) rfl ?_
  refine test (g.body.site 1) false rfl ?_
  refine test (g.body.site 3) false rfl ?_
  refine test (g.body.site 6) false rfl ?_
  refine test (g.body.site 9) false rfl ?_
  refine test (g.body.site 12) true rfl ?_
  refine At.write (g.body.site 27) 6 7 rfl ?_
  refine Records.pack (g.body.site 28) (fields t d) rfl ?_
  exact At.finish (g.body.site 29) (args t d none) rfl ⟨rfl,rfl,rfl⟩

end Next

end Algebra

end ViveProofs.Libraries.BTree
