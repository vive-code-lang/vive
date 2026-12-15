-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Lend.Open

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Resident.Stable (Indices)
variable {w u : Indices} {x : Site} {z : Turn} {back : Bool}

private theorem prefix_ (s : Adjacent x z w back c h) (r : x.Room w) (size : Sizes x z back w) (g : Cells x back w u) :
    Read u x.left h z.low ∧ u.map (x.left+10) = w.map (x.left+10) := by
  have away := r.left.apart r.right r.lr
  unfold Apart at away
  have max_ := size.left
  have min_ := size.child
  have keep (i : Nat) (region : x.left < i ∧ i < x.left+1+z.low.count ∨
      x.left+10 ≤ i ∧ i ≤ x.left+10+z.low.count) : u.map i=w.map i := by
    apply g.left i (by omega) (by omega)
    all_goals cases back <;> simp [targetKey,targetEdge] at * <;> omega
  exact ⟨(original s).left.moved (fun _ hi => keep _ (by omega)) (fun _ hi _ => keep _ (by omega)),
    keep _ (by omega)⟩

theorem readBoth (s : Adjacent x z w back c h) (r : x.Room w) (size : Sizes x z back w) (g : Cells x back w u) :
    Read u x.left h (z.left (!back)) ∧ Read u x.right h (z.right (!back)) := by
  have old := original s
  have low := (prefix_ s r size g).1
  have high : Read u (dst x back) h z.high :=
    old.right.moved (fun i hi => g.keys i (size.right ▸ hi))
      (fun i hi on => g.edges i (size.right ▸ hi) (s.right.edge on))
  have link : h ≠ 0 → u.map (targetEdge x back) = z.pivot.addr :=
    fun on => (g.link (s.right.edge on)).trans (old.link on)
  have key := g.key.trans s.key
  cases back with
  | true =>
    exact ⟨low,Read.join (l:=.one z.pivot) (r:=z.high) (Read.one link) key high⟩
  | false =>
    have four : z.low.count=4 := size.child
    refine ⟨Read.join (r:=.one z.pivot) low ?_ ?_,high⟩
    · rw [four];exact key
    rw [four];exact Read.one link

theorem headers (s : Adjacent x z w back c h) (r : x.Room w) (size : Sizes x z back w) (g : Cells x back w u)
    (same : w.Same u) (smaller : u.map (sibling x back)=count x back w-1) (five : u.map (child x back)=5) :
    Header u x.left h (z.left (!back)).count ∧ Header u x.right h (z.right (!back)).count := by
  have a := s.left.hdr.count
  have b := s.right.hdr.count
  have four := size.child
  have both : u.map x.left=(z.left (!back)).count ∧ u.map x.right=(z.right (!back)).count := by
    cases back <;> simp [sibling,count,child,Turn.left,Turn.right,Row.count] at * <;> omega
  exact ⟨⟨r.left.moved same,size.low.2,both.1,fun leaf => (prefix_ s r size g).2.trans (s.left.hdr.marker leaf)⟩,
    ⟨r.right.moved same,size.high.2,both.2,fun leaf => g.marker (s.right.hdr.marker leaf)⟩⟩

end ViveProofs.Libraries.BTree.Pages.Lend
