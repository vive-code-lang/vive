-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Delete.Scan

namespace ViveProofs.Libraries.BTree.Pages

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

namespace Delete

variable {v : Arena} {x : Entry.Needle v} {w : Indices} {r : Row}
  {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

theorem inLeaf (g : Layout p q v.projection) (width : w.size < UInt64.size) (b : Block w a 0 r)
    (c : Search.Choice x lo r i hit) :
    Runs p pol q m (leaf hit) (chosen x root w a f i hit) (post x root w (r.part a) 1 lo f m) := by
  intro frame
  cases c with
  | child low window =>
    have rank := b.kids.flatRank low
    have absent := (window.empty (by omega)).1
    exact At.finish (g.body.site 10) (fields x w root f none) rfl
      ⟨w,f,none,r.part a,[],rfl,rfl,rfl,⟨b.live,rfl,by omega,.refl⟩,.miss absent rfl⟩
  | found low yes =>
    have := b.hdr.size
    have := b.hdr.count
    have := b.hdr.bound
    have rank := b.kids.flatRank (Nat.le_of_lt low)
    rw [rank.2] at yes
    obtain ⟨_,_,_,mem,ran,u,rfl,rfl,same,e⟩ := Leaf.worker (a:=a) (i:=i) (pol:=pol) (m:=m) g.erase width (by omega) (by omega)
    subst mem
    obtain ⟨t,tree,removed⟩ := Leaf.correct (free:=f) b low e
    let k := w.map (a+1+i)
    refine At.clear (g.body.site 18) 14 rfl ?_
    refine At.call g.links.erase (g.body.site 19) (fun s => (s.set 0 u.slot).set 14 (reg k)) ran rfl (restore_pair rfl) ?_
    refine At.write (g.body.site 20) 5 k.toUInt64 rfl ?_
    exact At.finish (g.body.site 21) (fields x u root f (some k)) rfl
      ⟨u,f,some k,t,[],rfl,rfl,rfl,tree,.hit yes removed⟩

end Delete

end ViveProofs.Libraries.BTree.Pages
