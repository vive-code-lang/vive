-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Drain

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Drop

def code (drain free : String) : List Instr :=
  [.step (.call drain [] [0] []) 1 3,
   .step (.call free [] [0] []) 2 3,
   .ret true,
   .step (.unpack 0 [1, 2, 3, 4, 5, 6, 7]) 4 4,
   .step (.drop 2) 5 5,
   .step (.drop 3) 6 6,
   .step (.drop 1) 7 7,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  drain : Target p
  free : Target p
  body : Body q (code drain.name free.name) 7
  all_ : Drain.Layout p drain.proc
  last : Body free.proc Empty.code 7

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 0
  let u ← target p q 1
  return ⟨t,u,(← body? q (code t.name u.name) 7).down,← Drain.inspect p t.proc,(← body? u.proc Empty.code 7).down⟩

def finish (v : Arena) (x : Interval) (m : Memory) := Empty.dispose v (Drain.releaseAll v x m)

theorem worker (g : Layout p q) (fit : Fits v z) (ok : Consuming v s x) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[some (value v s x)]) m true #[none] (finish v x m) := by
  let mem := Drain.releaseAll v x m
  let y := Drain.atEnd x
  obtain ⟨_,out,ran,valid⟩ := Drain.worker (pol:=pol) (m:=m) g.all_ fit ok
  obtain ⟨_,last⟩ := Empty.worker (p:=p) (pol:=pol) (m:=mem) g.last valid
  have no : ¬(Drain.atEnd x).live := Nat.lt_irrefl _
  simp only [Empty.finish,Empty.result,no,decide_false,↓reduceIte,Bool.not_false] at last
  apply Produces.returns
  refine Produces.start g.body (n:=8) (s:=Bank.empty.set 0 (some (value v s x))) ?_ rfl
  refine At.call g.drain (g.body.site 0) (·.set 0 (some (value v out y))) ran rfl
    (restore_set rfl) ?_
  refine At.call g.free (g.body.site 1) (·.set 0 none) last rfl (restore_set rfl) ?_
  exact At.finish (g.body.site 2) #[none] rfl ⟨rfl,rfl,rfl⟩

def direct : List Instr := [.step (.drop 0) 1 1,.ret true]

def item (v : Arena) (set : Bool) := if set then Value.record [v.object] else v.object

/-- Record disposal releases the links, then residents in reverse slot
    order, then the node table. It does not traverse keys in order. -/
def physical (v : Arena) (m : Memory) :=
  release v.table (release v.entries (release (.owner v.links.id_ v.links.table) m))

theorem map (body : Body q direct 0) (v : Arena) (set : Bool) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (item v set)]) m true #[none] (physical v m) := by
  apply Produces.returns
  refine Produces.start body (n:=1) (s:=Bank.empty.set 0 (some (item v set))) ?_ rfl
  refine Into.dispose (body.site 0) (item v set) rfl ?_
  refine At.finish (body.site 1) #[none] rfl ⟨rfl,rfl,?_⟩
  cases set <;> simp [item,physical,Arena.object,release]

end Drop

end Into

end ViveProofs.Libraries.BTree
