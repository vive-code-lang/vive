-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.History

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Empty

open Resident.Stable.Scratch (retire)

def code : List Instr :=
  [.step (.unpack 0 [1, 2, 3, 4, 5, 6, 7]) 1 1,
   .step (.releaseEmpty 2) 2 5,
   .step (.drop 3) 3 3,
   .step (.drop 1) 4 4,
   .ret true,
   .step (.pack 0 [1, 2, 3, 4, 5, 6, 7]) 6 6,
   .ret false]

def elements (v : Arena) (m : Memory) := {m with held := m.held-v.cells.size}
def dispose (v : Arena) (m : Memory) := retire v.nodes (retire v.links (elements v m))

theorem released (v : Arena) (m : Memory) : (dispose v m).released = (m.released.push v.links.id_).push v.nodes.id_ := rfl

private theorem remove (site : q.code[pc]? = some (.step (.releaseEmpty i) y z))
    (read : liveAt (packed n u) i = .ok (.indexed k data))
    (ok : k=0 → At p pol q n y {m with held := m.held-data.size} (u.set i none) P)
    (no : 0<k → At p pol q n z m u P) : At p pol q n pc m u P := by
  by_cases zero : k=0
  · refine At.advance site (ok:=true) ?_ (ok zero)
    simp [runOp,read,zero,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  · refine At.advance site (ok:=false) ?_ (no (Nat.pos_of_ne_zero zero))
    simp [runOp,read,zero,bind,pure,Except.bind,Except.pure]

def finish (v : Arena) (s : Cursor) (x : Interval) := if x.live then some (value v s x) else none
def result (v : Arena) (x : Interval) (m : Memory) := if x.live then m else dispose v m

/-- Empty-only release either restores the entire original cursor
    or retires the exact capacity and both original owner identities. -/
theorem worker (body : Body q code 7) (ok : Consuming v s x) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[some (value v s x)]) m (!decide x.live)
      #[finish v s x] (result v x m) := by
  apply StructuralKeys.Owned.returns
  refine Produces.start body (n:=8) (s:=Bank.empty.set 0 (some (value v s x))) ?_ rfl
  refine Records.unpack (body.site 0) (Step.fields v s x) rfl ?_
  refine remove (k:=x.length) (data:=s.cells) (body.site 1) rfl ?_ ?_
  · intro no
    have blank : ¬x.live := by unfold Interval.live; unfold Interval.length at no; omega
    refine Resident.Stable.Scratch.drop (body.site 2) s.path rfl ?_
    refine Resident.Stable.Scratch.drop (body.site 3) v.nodes rfl ?_
    refine At.finish (body.site 4) #[none] rfl ?_
    simp [StructuralKeys.Owned.output,finish,result,blank,dispose,retire,elements,ok.items.size,ok.same.size,ok.same.id_]
  · intro hit
    have live_ : x.live := by unfold Interval.live; unfold Interval.length at hit; omega
    refine Records.pack (body.site 5) (Step.fields v s x) rfl ?_
    refine At.finish (body.site 6) #[some (value v s x)] rfl ?_
    simp [StructuralKeys.Owned.output,finish,result,live_]

end Empty

end Into

end ViveProofs.Libraries.BTree
