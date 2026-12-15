-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Size.Walk

namespace ViveProofs.Libraries.BTree.Divide.Size

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {pol : RunPolicy} {t : Target p} {m : Memory} {v : Arena}

private theorem enter (g : Layout t) (b : Block v.nodes a h r)
    (branch : h≠0 → ∀ s, At p pol t.proc 11 8 m (base v a n r 0 s) (post v a (n+r.slots.length) m)) :
    ∃ fuel, Returns p pol fuel (Machine.frame t.proc (args v a n)) m true (args v a (n+r.slots.length)) m := by
  have := b.hdr.size
  apply Produces.returns
  refine Produces.start g (n:=11) (s:=bank v a n Bank.empty) ?_ rfl
  refine v.load (g.site 0) (i:=a) (by omega) b.hdr.count rfl rfl ?_
  refine At.bin (g.site 1) (add n r.count) rfl ?_
  refine At.bin (g.site 2) (add a 10) rfl ?_
  refine v.load (g.site 3) (i:=a+10) (by omega) rfl rfl rfl ?_
  refine testZero (g.site 4) (v.nodes.sized _) rfl ?_ ?_
  · intro off
    have leaf : h=0 := by by_cases z : h=0;exact z;exact (b.edge z off).elim
    subst h
    rw [b.kids.leaf.2]
    exact At.finish (g.site 5) (args v a (n+r.count)) rfl ⟨rfl,rfl,rfl⟩
  intro on
  refine At.set (g.site 6) r.count.toUInt64 rfl ?_
  refine At.set (g.site 7) 0 rfl ?_
  exact At.rebase (branch (fun h => on (b.hdr.marker h))) rfl

/-- Count the whole reachable subtree by visits to node pages.
    The accumulator uses wrapping word addition. -/
theorem worker (g : Layout t) (live : Live v.nodes (h+1) x) : counts p pol t m v x := by
  induction h generalizing x with
  | zero =>
    obtain ⟨r,eq,b⟩ := live.unpack
    have same : x.slots=r.slots := congrArg Part.slots eq
    intro n
    rw [same]
    exact enter g b (fun bad => (bad rfl).elim)
  | succ h next =>
    obtain ⟨r,eq,b⟩ := live.unpack
    have same : x.slots=r.slots := congrArg Part.slots eq
    intro n
    rw [same]
    exact enter g b (fun _ => kids g b (fun j low => next (b.kids j low).1) (by omega))

end ViveProofs.Libraries.BTree.Divide.Size
