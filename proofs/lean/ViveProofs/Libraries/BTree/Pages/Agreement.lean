-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Placed

namespace ViveProofs.Libraries.BTree.Pages

private theorem order {r s : Row} (count : r.count=s.count)
    (agree : ∀ i, i≤r.count → (r.child i).pages=(s.child i).pages) : r.pages=s.pages := by
  induction r generalizing s with
  | one a =>
    cases s with
    | one b => exact agree 0 (by omega)
    | more b k s => simp [Row.count] at count
  | more a k r ih =>
    cases s with
    | one b => simp [Row.count] at count
    | more b l s =>
      have first : a.pages=b.pages := agree 0 (by omega)
      have tail : r.pages=s.pages :=
        ih (by simpa [Row.count] using count) (fun i low => agree (i+1) (by simp only [Row.count];omega))
      simp only [Row.pages,first,tail]

/-- The live page inventory is determined by the physical root,
    counts and first-edge markers. -/
theorem Live.agree (x : Live w h s) (y : Live w d t) (eq : s.addr=t.addr) : s.pages=t.pages := by
  induction x generalizing d t with
  | gap =>
    cases y with
    | gap => rfl
    | @node a _ _ hdr _ _ _ => have := hdr.positive;change 0=a at eq;omega
  | @node a h r hdr read filled kids ih =>
    cases y with
    | gap => have := hdr.positive;change a=0 at eq;omega
    | @node b d t hd rd fl ks =>
      change a=b at eq
      subst b
      let left : Block w a h r := ⟨hdr,read,fun i lo => ⟨kids i lo,filled i lo⟩⟩
      let right : Block w a d t := ⟨hd,rd,fun i lo => ⟨ks i lo,fl i lo⟩⟩
      have count := hdr.count.symm.trans hd.count
      refine congrArg (a :: ·) (order count ?_)
      intro i low
      have bound := count ▸ low
      by_cases leaf : h=0
      · have same : d=0 := by
          by_cases z : d=0
          · exact z
          exact (right.edge z (hdr.marker leaf)).elim
        subst h;subst d
        rw [(left.kids i low).isGap,(right.kids i bound).isGap]
      have live : d≠0 := fun z => left.edge leaf (hd.marker z)
      exact ih i low (ks i bound) ((read.child i low leaf).symm.trans (rd.child i bound live))

theorem Placed.agree (x : Placed v s h) (y : Placed v t d) : s.pages=t.pages :=
  x.root.live.agree y.root.live (x.addr.trans y.addr.symm)

end ViveProofs.Libraries.BTree.Pages
