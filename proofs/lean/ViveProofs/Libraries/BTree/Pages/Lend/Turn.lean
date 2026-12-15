-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Neighbors

namespace ViveProofs.Libraries.BTree.Pages.Lend

/-- A rotation changes the parent separator and the owner of
    the middle subtree. Both descriptions flatten in the same order. -/
structure Turn where
  low : Row
  first : Nat
  pivot : Part
  last : Nat
  high : Row

namespace Turn

def left (z : Turn) (back : Bool) := if back then z.low.join z.first (.one z.pivot) else z.low
def key (z : Turn) (back : Bool) := if back then z.last else z.first
def right (z : Turn) (back : Bool) := if back then z.high else .more z.pivot z.last z.high
def row (z : Turn) (x : Site) (c : Window) (back : Bool) := c.wrap (x.pair (z.left back) (z.key back) (z.right back))
def tree (z : Turn) (x : Site) (c : Window) (back : Bool) := (z.row x c back).part x.parent

theorem order (z : Turn) : (z.tree x c (!back)).slots = (z.tree x c back).slots := by
  cases back <;> simp [tree,row,left,key,right,Site.pair,Row.part,Row.slots,List.append_assoc]

theorem pages (z : Turn) : (z.tree x c back).pages.Perm (z.tree x c (!back)).pages := by
  have g (d : Bool) : (z.tree x c d).pages.Perm
      (x.addresses ++ (c.left.pages ++ z.low.pages ++ z.pivot.pages ++ z.high.pages ++ c.right.pages)) := by
    have q := x.pageOrder c (z.left d) (z.key d) (z.right d)
    change (z.tree x c d).pages.Perm _ at q
    cases d <;> simpa [left,right,Row.pages,List.append_assoc] using q
  exact (g back).trans (g (!back)).symm

theorem isolate (l r : Row) (slot : Nat) (back : Bool) (live : 0 < (if back then l else r).count) :
    ∃ z : Turn, l=z.left back ∧ slot=z.key back ∧ r=z.right back := by
  cases back with
  | false =>
    cases r with
    | one _ => simp [Row.count] at live
    | more t k r => exact ⟨⟨l,slot,t,k,r⟩,rfl,rfl,rfl⟩
  | true =>
    change 0 < l.count at live
    obtain ⟨a,k,b,eq,at_⟩ := l.cut (i:=l.count-1) (by omega)
    have size := congrArg Row.count eq
    rw [Row.count_join] at size
    have tail := b.only (by omega)
    exact ⟨⟨a,k,b.child 0,slot,r⟩,eq.trans (congrArg (a.join k) tail),rfl,rfl⟩

end Turn

end ViveProofs.Libraries.BTree.Pages.Lend
