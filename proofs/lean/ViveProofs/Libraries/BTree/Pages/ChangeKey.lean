-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Parent

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

def fork (l : Part) (k : Nat) (r : Part) := Row.more l k (.one r)

namespace Window

def aroundLeft (c : Window) (k : Nat) (r : Part) := Window.mk c.left (.row (c.right.after (.one r)) k)
def aroundRight (c : Window) (l : Part) (k : Nat) := Window.mk (.row (c.left.before (.one l)) k) c.right

theorem leftRow (c : Window) (l r : Part) (k : Nat) :
    c.wrap (fork l k r) = (c.aroundLeft k r).wrap (.one l) := by
  unfold wrap aroundLeft
  cases c.right <;> simp [Side.after,Row.join,fork]

theorem rightRow (c : Window) (l r : Part) (k : Nat) :
    c.wrap (fork l k r) = (c.aroundRight l k).wrap (.one r) := by
  rw [leftRow]
  unfold wrap aroundLeft aroundRight
  cases c.left <;> simp [Side.after,Side.before,Row.assoc]

theorem changeKey (c : Window) (b : Block w a h (c.wrap (fork l k r))) (nd : ((c.wrap (fork l k r)).part a).pages.Nodup)
    (fit : val < UInt64.size) :
    let u := w.write (a+1+c.left.count) val
    Block u a h (c.wrap (fork l val r)) ∧
      Recycled w u ((c.wrap (fork l k r)).part a).pages ((c.wrap (fork l val r)).part a).pages [] free free := by
  let u := w.write (a+1+c.left.count) val
  let old := c.wrap (fork l k r)
  let now := c.wrap (fork l val r)
  have cp : now.pages=old.pages := by simp [now,old,fork,Row.pages]
  have size : now.count=old.count := by simp [now,old,fork,Row.count]
  have right := b.hdr.size
  have bound : c.left.count+1+c.right.count ≤ 9 := by simpa [fork,Row.count] using b.hdr.bound
  have e : Changed w u [a] := .write b.hdr.toExtent (by simp) (by omega) (by omega)
  have keep (i : Nat) (ne : a+1+c.left.count ≠ i) : u.map i=w.map i := w.kept ne
  have hdr : Header u a h now.count :=
    ⟨b.hdr.toExtent.moved e.toSame,size ▸ b.hdr.bound,(keep a (by omega)).trans (b.hdr.count.trans size.symm),
      fun leaf => (keep _ (by omega)).trans (b.hdr.marker leaf)⟩
  have edge := (c.read.mp b.read).2.1.child
  have mid : Read u (a+c.left.count) h (fork l val r) := by
    refine Read.fork ?_ ?_ ?_
    · exact fun on => (keep _ (by omega)).trans (edge 0 (by omega) on)
    · rw [show a+c.left.count+1=a+1+c.left.count by omega]
      exact w.at_write (by omega) fit
    exact fun on => (keep _ (by omega)).trans (edge 1 (by simp [fork,Row.count]) on)
  have frame : Border w u a h c.left.count c.right.count 1 1 :=
    ⟨fun _ lo => keep _ (by omega),fun _ lo _ => keep _ (by omega),
      fun _ lo => keep _ (by omega),fun _ lo _ => keep _ (by omega)⟩
  have kids : Family w h now := by
    obtain ⟨left,s,right⟩ := c.family.mp b.kids
    exact c.family.mpr ⟨left,Family.fork (s 0 (by omega)) (s 1 (by simp [fork,Row.count])),right⟩
  have healthy : Clear now.pages [a] := by
    have far := (List.nodup_cons.mp nd).1
    rw [cp]
    intro i mem bad
    have eq : i=a := by simpa using bad
    exact far (eq ▸ mem)
  have order : (old.part a).pages.Perm ([] ++ (now.part a).pages) := by simp [Row.part,cp]
  exact ⟨⟨hdr,c.replace b.read mid frame,kids.moved e healthy⟩,e.enlarge (by simp [Row.part]),order,.nil⟩

end Window

end ViveProofs.Libraries.BTree.Pages
