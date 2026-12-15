-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Prepare.Model
import ViveProofs.Libraries.BTree.Pages.Lend.Code

namespace ViveProofs.Libraries.BTree.Pages.Prepare

variable {x : Site} {c : Window} {l r : Row} {back : Bool}

theorem offset (pos : c.left.count=x.pos) : Lend.pos x back=c.left.count+back.toNat := by
  rw [pos]
  cases back <;> rfl

theorem inside (x : Site) (back : Bool) : back.toNat ≤ (x.pair l k r).count := by
  cases back <;> simp [Site.pair,Row.count]

theorem choose (pos : c.left.count=x.pos) :
    ((c.wrap (x.pair l k r)).child (Lend.pos x back)).addr = Lend.child x back := by
  rw [offset pos,c.child (inside x back)]
  cases back <;> rfl

theorem lower (pos : c.left.count=x.pos) :
    (c.wrap (x.pair l k r)).start (Lend.pos x back) = c.left.prev.length+(if back then l.slots.length+1 else 0) := by
  rw [offset pos,c.start (inside x back)]
  cases back <;> simp [Site.pair,Row.start,Row.part]

theorem upper (pos : c.left.count=x.pos) :
    (c.wrap (x.pair l k r)).stop (Lend.pos x back) =
      c.left.prev.length+l.slots.length+(if back then 1+r.slots.length else 0) := by
  rw [offset pos,c.stop (inside x back)]
  cases back <;> simp [Site.pair,Row.stop,Row.child,Row.start,Row.part];omega

theorem single (c : Window) (t : Part) :
    (c.wrap (.one t)).child c.left.count=t ∧
    (c.wrap (.one t)).start c.left.count=c.left.prev.length ∧
    (c.wrap (.one t)).stop c.left.count=c.left.prev.length+t.slots.length := by
  have zero : 0 ≤ (Row.one t).count := by omega
  exact ⟨c.child zero,c.start zero,by simpa [Row.stop,Row.start,Row.child] using c.stop zero⟩

end ViveProofs.Libraries.BTree.Pages.Prepare
