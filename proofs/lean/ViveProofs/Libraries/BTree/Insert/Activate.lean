-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Selection
import ViveProofs.Libraries.BTree.Entry.Replace.Slot
import ViveProofs.Libraries.BTree.Insert.Root.Go

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v u : Arena} {x : Entry.Needle v}

def staged (x : Entry.Needle v) (u : Arena) (b : Bank) : Bank
  | 0 => none
  | 1 => ref x.needle
  | 2 => none
  | 3 => u.nodes.slot
  | 4 => some u.entries
  | 5 => u.links.slot
  | 6 => reg u.root
  | 7 => word u.topNode
  | 8 => word u.freeNode
  | 9 => word u.top
  | 10 => word u.free
  | 18 => none
  | 41 => reg 0
  | i => b i

theorem admit (g : Layout p q v.projection) (permit : Admission x pol m u after) (tree : Stock u t h s) :
    Runs p pol q after 16 (staged x u) (spec x pol m) := by
  have eq := permit.same
  let y := eq.needle x
  have body : Layout p q u.projection := eq.projection ▸ g
  have go := descend (x:=y) (pol:=pol) (m:=after) body tree
  intro frame
  refine (At.rebase go ?_).weaken ?_
  · unfold staged
    rw [tree.top,tree.free]
    rfl
  rintro _ _ _ ⟨w,z,d,free,pos,rfl,rfl,rfl,done,hit⟩
  exact ⟨_,some pos,rfl,rfl,.prepared permit tree done (eq.found x hit)⟩

theorem refuse (g : Layout p q v.projection) (out : Selection x pol m u none after) :
    Runs p pol q after 64 (staged x u) (spec x pol m) := by
  intro frame
  refine Records.pack (g.body.site 64) (Entry.Replace.original u) rfl ?_
  exact At.finish (g.body.site 65) (args x u none) rfl ⟨u,none,rfl,rfl,out⟩

end ViveProofs.Libraries.BTree.Insert
