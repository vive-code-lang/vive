-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Lend.Turn
import ViveProofs.Libraries.BTree.Pages.Lend.Cells

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Resident.Stable (Indices)
variable {w u : Indices} {x : Site} {z : Turn} {back : Bool}

abbrev Adjacent (x : Site) (z : Turn) (w : Indices) (back : Bool) (c : Window) (h : Nat) :=
  Neighbors w x c h (z.left back) (z.key back) (z.right back)

structure Original (x : Site) (z : Turn) (back : Bool) (w : Indices) (h : Nat) : Prop where
  key : up x back w = z.key (!back)
  link : h ≠ 0 → edge x back w = z.pivot.addr
  left : Read w x.left h z.low
  right : Read w (src x back) h z.high

theorem original (s : Adjacent x z w back c h) : Original x z back w h := by
  cases back with
  | true =>
    have l : Read w x.left h (z.low.join z.first (.one z.pivot)) := s.left.read
    have len : w.map x.left=z.low.count+1 := by simpa [Turn.left,Row.count] using s.left.hdr.count
    refine ⟨?_,?_,l.before,s.right.read⟩
    · change w.map (x.left+w.map x.left)=z.first
      rw [show x.left+w.map x.left=x.left+1+z.low.count by omega]
      exact l.middle
    intro on
    change w.map (x.left+10+w.map x.left)=z.pivot.addr
    rw [show x.left+10+w.map x.left=x.left+z.low.count+1+10+0 by omega]
    exact l.after.child 0 (by omega) on
  | false =>
    have r : Read w x.right h ((Row.one z.pivot).join z.last z.high) := s.right.read
    exact ⟨r.middle,fun on => r.before.child 0 (by omega) on,s.left.read,r.after⟩

theorem families (s : Adjacent x z w back c h) (e : Changed w u x.addresses) :
    Family u h (z.left (!back)) ∧ Family u h (z.right (!back)) := by
  have l := s.left.kids.moved e s.remaining.2.1
  have r := s.right.kids.moved e s.remaining.2.2
  cases back with
  | true =>
    change Family u h (z.low.join z.first (.one z.pivot)) at l
    exact ⟨l.before,l.after.join (k:=z.last) r⟩
  | false =>
    change Family u h ((Row.one z.pivot).join z.last z.high) at r
    exact ⟨l.join r.before,r.after⟩

structure Sizes (x : Site) (z : Turn) (back : Bool) (w : Indices) : Prop where
  left : z.low.count ≤ 8
  right : z.high.count=suffix x back w
  child : (if back then z.high else z.low).count=4
  max_ : count x back w ≤ 9
  low : 4 ≤ (z.left (!back)).count ∧ (z.left (!back)).count ≤ 9
  high : 4 ≤ (z.right (!back)).count ∧ (z.right (!back)).count ≤ 9

theorem sizes (s : Adjacent x z w back c h) (four : w.map (child x back)=4) (live : 4 < count x back w) :
    Sizes x z back w := by
  have l := s.left.hdr.count
  have r := s.right.hdr.count
  have := s.left.hdr.bound
  have := s.right.hdr.bound
  constructor <;> cases back <;> simp [Turn.left,Turn.right,count,suffix,sibling,child,Row.count] at * <;> omega

end ViveProofs.Libraries.BTree.Pages.Lend
