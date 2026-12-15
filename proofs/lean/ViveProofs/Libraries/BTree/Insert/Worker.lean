-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Probe

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena}

/-- At capacity a duplicate never requests storage. With spare
    capacity even a hit can split full pages before comparison. -/
theorem worker (g : Layout p q v.projection) (x : Entry.Needle v) (ready : Available v) :
    Produces p pol (Machine.frame q (args x v none)) m (spec x pol m) := by
  let s := (Bank.empty.set 0 (some v.object)).set 1 (ref x.needle)
  have init := Traversal.initialSlots (n:=3) (args x v none) s rfl (by
    intro i low;simp [s,Bank.set,Bank.empty,show 0≠i by omega,show 1≠i by omega]) 42
  refine Produces.start g.body (n:=45) (s:=s) ?_ init
  refine At.write (g.body.site 0) 41 0 rfl ?_
  refine Records.unpack (g.body.site 1) (Entry.Replace.original v) rfl ?_
  refine At.write (g.body.site 2) 11 v.cells.size.toUInt64 rfl ?_
  refine At.write (g.body.site 3) 12 v.n.toUInt64 rfl ?_
  refine Resident.testEq (g.body.site 4) rfl rfl v.fit v.width ?_ ?_
  · intro full_;exact At.rebase (probe g ready full_) rfl
  intro spare
  have room : v.n<v.cells.size := by have := v.length;omega
  rcases ready.index with z|⟨t,h,free,shape⟩
  · have := z.capacity;omega
  exact At.rebase (admit g (.spare room) shape) rfl

end ViveProofs.Libraries.BTree.Insert
