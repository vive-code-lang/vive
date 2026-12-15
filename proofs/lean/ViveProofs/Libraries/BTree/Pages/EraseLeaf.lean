-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Leaf
import ViveProofs.Libraries.BTree.Pages.Border

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)
variable {w u : Indices} {r : Row}

theorem Ready.isGap (x : Ready w 0 t) : t=Part.gap := by
  cases x.1
  rfl

theorem Family.leaf (x : Family w 0 r) : r.pages=[] ∧ r.slots.length=r.count := by
  induction r with
  | one c =>
    have eq : c=Part.gap := (x 0 (by omega)).isGap
    subst c
    exact ⟨rfl,rfl⟩
  | more c k r ih =>
    have eq : c=Part.gap := (x 0 (by omega)).isGap
    subst c
    have h := ih (fun i low => x (i+1) (by simp only [Row.count];omega))
    simp [Row.pages,Row.slots,Row.count,Part.gap,h.1,h.2]

theorem Ready.gap : Ready w 0 .gap := ⟨.gap,fun no => (no rfl).elim⟩

namespace Leaf

private theorem border (e : Erased w u a i count) (size : count=i+1+n) : Border w u a 0 i n 1 0 := by
  refine ⟨?_,fun _ _ no => (no rfl).elim,?_,fun _ _ no => (no rfl).elim⟩
  · intro j low
    simpa only [if_pos low] using e.key j (by omega)
  intro j low
  rw [show a+i+0+1+j=a+1+(i+j) by omega,e.key _ (by omega),if_neg (by omega),show a+1+(i+j+1)=a+i+1+1+j by omega]

theorem change (hdr : Header w a 0 n) (e : Erased w u a i n) : Changed w u [a] := by
  have := hdr.bound
  exact .page e.toSame hdr.toExtent (by simp) (fun _ other => e.kept _ (by omega))

theorem rebuild (c : Window) (b : Block w a 0 (c.wrap (.more x slot (.one y))))
    (e : Erased w u a c.left.count (w.map a)) :
    Block u a 0 (c.wrap (.one .gap)) ∧ w.map (a+1+c.left.count)=slot ∧ x=.gap ∧ y=.gap := by
  have n := b.hdr.count
  have bound := b.hdr.bound
  simp only [Window.count,Row.count] at n bound
  have empty : Clear c.rest [a] := by
    have eq := b.kids.leaf.1
    simp only [Window.pages,List.append_eq_nil_iff] at eq
    simp [Window.rest,Clear,eq.1.1,eq.2]
  have edit := change b.hdr (b.hdr.count ▸ e)
  have hdr : Header u a 0 (c.wrap (.one .gap)).count := by
    refine ⟨b.hdr.toExtent.moved e.toSame,by simp only [Window.count,Row.count];omega,?_,fun _ => ?_⟩
    · rw [e.header,Window.count,Row.count];omega
    rw [e.kept _ (by omega),b.hdr.marker rfl]
  have read := c.replace b.read (Read.one (c:=.gap) (fun on => (on rfl).elim)) (border e n)
  have kids := c.rejoin b.kids edit empty (Family.one Ready.gap)
  have at_ := (c.read.mp b.read).2.1.key 0 (by simp [Row.count])
  have both := (c.family.mp b.kids).2.1
  exact ⟨⟨hdr,read,kids⟩,by rw [show a+1+c.left.count=a+c.left.count+1+0 by omega];exact at_,
    (both 0 (by omega)).isGap,(both 1 (by simp [Row.count])).isGap⟩

end Leaf

end ViveProofs.Libraries.BTree.Pages
