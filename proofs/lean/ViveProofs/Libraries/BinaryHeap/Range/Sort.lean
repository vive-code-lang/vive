-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Range.Build
import ViveProofs.Libraries.BinaryHeap.Range.Drain

namespace ViveProofs.Libraries.BinaryHeap.Range

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
open StructuralKeys (Plan)

def code (build drain : String) : List Instr :=
  [.step (.len 3 0) 1 1,
   .step (.cmp .le (.reg 1) (.reg 2)) 2 7,
   .step (.cmp .le (.reg 2) (.reg 3)) 3 7,
   .step (.bin .sub 4 (.reg 2) (.reg 1)) 4 4,
   .step (.call build [] [0, 1, 4] []) 5 7,
   .step (.call drain [] [0, 1, 4] []) 6 7,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (k : Plan) where
  first : Target p
  last : Target p
  build : Build p first.proc k
  drain : Drain p last.proc k
  body : Body q (code first.name last.name) 2

def inspect (p : Checked) (q : CheckedProc) (k : Plan) : Option (Layout p q k) := do
  let a ← target p q 4
  let b ← target p q 5
  return ⟨a,b,←build? p a.proc k,←drain? p b.proc k,(←body? q (code a.name b.name) 2).down⟩

def post (k : Plan) (cap : Nat) (xs : Storage) (lo hi : Nat) (m : Memory) : Post := fun ok fields after =>
  (ok=true ↔ lo≤hi ∧ hi≤xs.size) ∧ after=m ∧
    if ok then ∃ ys, fields=args cap ys lo hi ∧ Change k lo xs ys ∧
      Edits lo hi (contents xs) (contents ys) ∧ OrderedRange k.order lo hi (contents ys)
    else fields=args cap xs lo hi

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem run_ (g : Layout p q k) (cap : Nat) (valid : Ready k xs) (low : lo≤hi) (high : hi≤xs.size) :
    ∀ s, At p pol q 5 3 m (input cap xs lo hi s) (post k cap xs lo hi m) := by
  let n := hi-lo
  have end_ : n+lo=hi := Nat.sub_add_cancel low
  have room : n+lo≤xs.size := by omega
  obtain ⟨_,_,_,before,one,mid,rfl,rfl,first,prefix_,heap⟩ :=
    build (m:=m) (pol:=pol) (cap:=cap) g.build valid room
  subst before
  obtain ⟨_,_,_,after,two,ys,rfl,rfl,last,edit,sort⟩ :=
    drain (m:=m) (pol:=pol) (cap:=cap) g.drain prefix_.ready (prefix_.size.symm ▸ room)
  subst after
  have change := prefix_.trans edit
  have result : HeapSort k.order n (window xs lo) true (window ys lo) := .extract heap sort
  have moves := Edits.lift result.moves change.before
  have ordered := OrderedRange.of_shift result.sorted
  rw [end_] at moves ordered
  intro s
  refine At.bin (g.body.site 3) (subtract low) rfl ?_
  refine At.call g.first (g.body.site 4) (·.set 0 (some (.buffer cap mid))) one rfl (restore_set rfl) ?_
  refine At.call g.last (g.body.site 5) (fun t => (t.set 0 (some (.buffer cap ys))).set 4 (reg (min n 1)))
    two rfl (restore_pair rfl) ?_
  exact At.finish (g.body.site 6) (args cap ys lo hi) rfl ⟨by simp [low,high],rfl,ys,rfl,change,moves,ordered⟩

theorem worker (g : Layout p q k) (cap : Nat) (valid : Ready k xs) (one : lo<UInt64.size) (two : hi<UInt64.size) :
    Produces p pol (Machine.frame q (args cap xs lo hi)) m (post k cap xs lo hi m) := by
  refine Produces.start g.body (n:=5) (s:=input cap xs lo hi Bank.empty) ?_ rfl
  refine At.write (g.body.site 0) 3 xs.size.toUInt64 rfl ?_
  refine Resident.testLE (g.body.site 1) one two rfl rfl ?_ ?_
  · intro low
    refine Resident.testLE (g.body.site 2) two valid.width rfl rfl ?_ ?_
    · exact fun high => At.rebase (run_ g cap valid low high) rfl
    intro outside
    exact At.finish (g.body.site 7) (args cap xs lo hi) rfl ⟨by simp;omega,rfl,rfl⟩
  intro reversed
  exact At.finish (g.body.site 7) (args cap xs lo hi) rfl ⟨by simp;omega,rfl,rfl⟩

end ViveProofs.Libraries.BinaryHeap.Range
