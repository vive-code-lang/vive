-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Pop.Sink
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.BinaryHeap.Pop

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

private theorem take (site : q.code[pc]?=some (.step (.take 2 1) y z))
    (live : 0<xs.size) (data : liveAt (packed 12 s) 2=.ok (.buffer cap (last xs live)))
    (more : At p pol q 12 y m ((s.set 2 (some (.buffer cap (rest xs live)))).set 1 (some (contents xs 0))) P) :
    At p pol q 12 pc m s P := by
  refine At.advance site (ok:=true) ?_ more
  simp only [take_buffer data,back live,packed_set,rest]

theorem worker (g : Layout p q key) (ok : Ordered key xs) (cap : Nat) :
    Produces p pol (Machine.frame q (args cap xs none)) m (post key cap xs m) := by
  let bank := Bank.empty.set 0 (some (object cap xs))
  refine Produces.start g.body (n:=12) (s:=bank) ?_ rfl
  refine Records.unpack (g.body.site 0) [.buffer cap xs] rfl ?_
  refine At.write (g.body.site 1) 3 xs.size.toUInt64 rfl ?_
  refine Resident.testEq (g.body.site 2) (j:=0) rfl rfl ok.width (by decide) ?_ ?_
  · intro zero
    refine Records.pack (g.body.site 3) [.buffer cap xs] rfl ?_
    exact At.finish (g.body.site 4) (args cap xs none) rfl ⟨xs,none,rfl,rfl,.empty zero⟩
  intro yes
  have live : 0<xs.size := by omega
  have limit : xs.size-1≤(rest xs live).size := by rw [remaining];omega
  obtain ⟨ready,hole⟩ := gap ok live
  have more := sink (cap:=cap) (x:=contents xs 0) (m:=m) (pol:=pol) (P:=post key cap xs m) g ready limit hole
    (fun out repair => ⟨out,_,rfl,rfl,.root live repair⟩)
  refine At.bin (g.body.site 5) (subtract (show 1≤xs.size by omega)) rfl ?_
  refine swap (g.body.site 6) ok.width live (show xs.size-1<xs.size by omega) rfl rfl rfl ?_
  refine take (g.body.site 7) live rfl ?_
  refine At.write (g.body.site 11) 4 0 rfl ?_
  exact At.rebase more rfl

end ViveProofs.Libraries.BinaryHeap.Pop
