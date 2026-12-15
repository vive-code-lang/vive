-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Delete.Walk

namespace ViveProofs.Libraries.BTree.Pages.Delete

open Vive.Core Reference Library IndexedSort
variable {v : Arena} {x : Entry.Needle v} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def args (x : Entry.Needle v) := fields x v.nodes v.root v.freeNode.toNat none

private def initial (x : Entry.Needle v) :=
  let b := ((Bank.empty.set 0 v.nodes.slot).set 1 (ref v.entries)).set 2 (ref x.needle)
  (b.set 3 (reg v.root)).set 4 (reg v.freeNode.toNat)

theorem start (g : Layout p q v.projection)
    (loop : Runs p pol q m 4 (pending x v.root v.nodes v.root v.freeNode.toNat 1) P) :
    Produces p pol (Machine.frame q (args x)) m P := by
  have init : args x ++ Array.replicate 25 none = packed 31 (initial x) := by
    refine Traversal.initialSlots (n:=6) _ (initial x) rfl ?_ 25
    intro i low
    simp [initial,Bank.empty,Bank.set,show 0≠i by omega,show 1≠i by omega,show 2≠i by omega,
      show 3≠i by omega,show 4≠i by omega]
  refine Produces.start g.body (n:=31) (s:=initial x) ?_ init
  refine At.write (g.body.site 0) 29 1 rfl ?_
  refine At.write (g.body.site 1) 30 0 rfl ?_
  refine At.write (g.body.site 2) 6 v.root.toUInt64 rfl ?_
  refine At.write (g.body.site 3) 7 1 rfl ?_
  exact At.rebase loop rfl

/-- The current layout can change even on a miss. The answer
    refers to the original key order throughout the descent. -/
theorem worker (g : Layout p q v.projection) (x : Entry.Needle v) (place : Placed v t h) :
    Produces p pol (Machine.frame q (args x)) m (post x v.root v.nodes t (h+1) 0 v.freeNode.toNat m) := by
  obtain ⟨r,eq,b⟩ := place.root.live.unpack
  have list_ : t.slots=r.slots := congrArg Part.slots eq
  have live : h≠0 → 0<r.count := fun on => b.hdr.count ▸ place.root.branch on
  have window : Entry.Window x 0 (0+r.slots.length) := by
    rw [←list_,place.length,Nat.zero_add]
    exact .whole x
  have loop := walk (pol:=pol) (m:=m) g x v.root h v.nodes r t.addr v.freeNode.toNat 0 1 b
    (eq ▸ place.root.distinct) v.words (UInt64.toNat_lt _) live (list_ ▸ place.keys) window
  rw [←eq,place.addr] at loop
  exact start g loop

end ViveProofs.Libraries.BTree.Pages.Delete
