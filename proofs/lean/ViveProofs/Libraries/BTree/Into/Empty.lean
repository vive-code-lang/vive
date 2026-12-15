-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.History
import ViveProofs.Libraries.BTree.Entry.Replace.Slot

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Empty

open Resident.Stable.Scratch (retire)

private def restore (fields : List Nat) : List Instr :=
  [.step (.unpack 0 fields) 1 1,
   .step (.releaseEmpty 2) 2 5,
   .step (.drop 3) 3 3,
   .step (.drop 1) 4 4,
   .ret true,
   .step (.pack 0 fields) 6 6,
   .ret false]

def code := restore [1,2,3,4,5,6,7]
def mapCode := restore [1,2,3,4,5,6,7,8]

def elements (v : Arena) (m : Memory) := {m with held := m.held-v.cells.size}
def dispose (v : Arena) (m : Memory) := retire v.nodes (retire v.links (elements v m))

theorem released (v : Arena) (m : Memory) : (dispose v m).released = (m.released.push v.links.id_).push v.nodes.id_ := rfl

private theorem remove (site : q.code[pc]? = some (.step (.releaseEmpty i) y z))
    (read : liveAt (packed n u) i = .ok (.indexed k data))
    (ok : k=0 → At p pol q n y {m with held := m.held-data.size} (u.set i none) P)
    (no : 0<k → At p pol q n z m u P) : At p pol q n pc m u P := by
  by_cases zero : k=0
  · refine At.advance site (ok:=true) ?_ (ok zero)
    simp [runOp,read,zero,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]
  · refine At.advance site (ok:=false) ?_ (no (Nat.pos_of_ne_zero zero))
    simp [runOp,read,zero,bind,pure,Except.bind,Except.pure]

def finish (v : Arena) (s : Cursor) (x : Interval) := if x.live then some (value v s x) else none
def result (v : Arena) (x : Interval) (m : Memory) := if x.live then m else dispose v m

/-- Empty-only release either restores the entire original cursor
    or retires the exact capacity and both original owner identities. -/
theorem worker (body : Body q code 7) (ok : Consuming v s x) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[some (value v s x)]) m (!decide x.live)
      #[finish v s x] (result v x m) := by
  apply Produces.returns
  refine Produces.start body (n:=8) (s:=Bank.empty.set 0 (some (value v s x))) ?_ rfl
  refine Records.unpack (body.site 0) (Step.fields v s x) rfl ?_
  refine remove (k:=x.length) (data:=s.cells) (body.site 1) rfl ?_ ?_
  · intro no
    have blank : ¬x.live := by unfold Interval.live; unfold Interval.length at no; omega
    refine Resident.Stable.Scratch.drop (body.site 2) s.path rfl ?_
    refine Resident.Stable.Scratch.drop (body.site 3) v.nodes rfl ?_
    refine At.finish (body.site 4) #[none] rfl ?_
    simp [Post.exact,finish,result,blank,dispose,retire,elements,ok.items.size,ok.same.size,ok.same.id_]
  · intro hit
    have live_ : x.live := by unfold Interval.live; unfold Interval.length at hit; omega
    refine Records.pack (body.site 5) (Step.fields v s x) rfl ?_
    refine At.finish (body.site 6) #[some (value v s x)] rfl ?_
    simp [Post.exact,finish,result,live_]

def kept (v : Arena) := if v.n=0 then none else some v.object
def after_ (v : Arena) (m : Memory) := if v.n=0 then dispose v m else m

/-- Refusal returns the whole map. Success retires both arenas and every vacant slot. -/
theorem map (body : Body q mapCode 8) (v : Arena) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some v.object]) m (decide (v.n=0)) #[kept v] (after_ v m) := by
  apply Produces.returns
  refine Produces.start body (n:=9) (s:=Bank.empty.set 0 (some v.object)) ?_ rfl
  refine Records.unpack (body.site 0) (Entry.Replace.original v) rfl ?_
  refine remove (k:=v.n) (data:=v.cells) (body.site 1) rfl ?_ ?_
  · intro no
    refine Resident.Stable.Scratch.drop (body.site 2) v.links rfl ?_
    refine Resident.Stable.Scratch.drop (body.site 3) v.nodes rfl ?_
    refine At.finish (body.site 4) #[none] rfl ?_
    simp [Post.exact,kept,after_,no,dispose,elements]
  · intro yes
    refine Records.pack (body.site 5) (Entry.Replace.original v) rfl ?_
    refine At.finish (body.site 6) #[some v.object] rfl ?_
    simp [Post.exact,kept,after_,Nat.ne_of_gt yes]

end Empty

end Into

end ViveProofs.Libraries.BTree
