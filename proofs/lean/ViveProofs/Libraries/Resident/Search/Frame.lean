-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Workers.Gather
import ViveProofs.Libraries.Resident.Workers.Partition

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Search

def code (leaf partition gather search partitionAt insertion : String) : List Instr :=
  [.step (.set 24 (.lit 0)) 1 1,
   .step (.set 20 (.reg 4)) 2 2,
   .step (.set 21 (.reg 5)) 3 3,
   .step (.set 22 (.reg 6)) 4 4,
   .step (.set 23 (.reg 7)) 5 5,
   .step (.set 12 (.reg 4)) 6 6,
   .step (.set 13 (.reg 5)) 7 7,
   .step (.set 14 (.reg 7)) 8 8,
   .step (.set 15 (.lit 0)) 9 9,
   .step (.bin .sub 16 (.reg 13) (.reg 12)) 10 10,
   .step (.call leaf [] [16] []) 31 11,
   .step (.cmp .le (.reg 16) (.reg 14)) 12 15,
   .step (.bin .sub 14 (.reg 14) (.reg 16)) 13 13,
   .step (.call partition [] [0, 1, 2, 3, 12, 13, 8, 9] []) 14 33,
   .jump 23,
   .step (.set 14 (.lit 0)) 16 16,
   .step (.call gather [] [0, 1, 2, 3, 12, 13, 10] []) 17 33,
   .step (.bin .sub 18 (.reg 10) (.reg 12)) 18 18,
   .step (.bin .shr 19 (.reg 18) (.lit 1)) 19 19,
   .step (.bin .add 17 (.reg 19) (.reg 12)) 20 20,
   .step (.call search [] [0, 1, 2, 3, 12, 10, 17, 15] []) 21 33,
   .step (.call partitionAt [] [0, 1, 2, 3, 12, 13, 17, 8, 9] []) 22 33,
   .step (.drop 10) 23 23,
   .step (.cmp .le (.reg 8) (.reg 6)) 24 25,
   .step (.cmp .lt (.reg 6) (.reg 9)) 32 27,
   .step (.set 13 (.reg 8)) 26 26,
   .jump 28,
   .step (.set 12 (.reg 9)) 28 28,
   .step (.drop 8) 29 29,
   .step (.drop 9) 30 30,
   .jump 9,
   .step (.call insertion [] [0, 1, 2, 3, 12, 13, 24, 11] []) 32 33,
   .ret true,
   .ret false]

structure Layout (p : Checked) where
  engine : Engine p
  search : Target p
  gather : Target p
  body : Body search.proc
    (code engine.tuning.leaf.name engine.partition.name gather.name search.name engine.partitionAt.name engine.insertion.name) 17
  grouping : Body gather.proc (Gather.code engine.insertion.name engine.swapAt.name) 10

def inspect [DecidableEq Instr] (search : Target p) : Option (Layout p) := do
  let leaf ← target p search.proc 10
  let insertion ← target p search.proc 31
  let partition ← target p search.proc 13
  let gather ← target p search.proc 16
  let engine ← engine? p leaf insertion partition
  let grouping ← body? gather.proc (Gather.code engine.insertion.name engine.swapAt.name) 10
  let body ← body? search.proc
    (code engine.tuning.leaf.name engine.partition.name gather.name search.name engine.partitionAt.name engine.insertion.name) 17
  return ⟨engine,search,gather,body.down,grouping.down⟩

structure Request where
  lo : Nat
  hi : Nat
  rank : Nat
  credit : Nat

def args (w : Window) (data : Storage) (c : Request) :=
  w.childArgs data ++ #[reg c.lo,reg c.hi,reg c.rank,reg c.credit]

def entry (w : Window) (data : Storage) (c : Request) (s : Bank) :=
  ((((w.child data s).set 4 (reg c.lo)).set 5 (reg c.hi)).set 6 (reg c.rank)).set 7 (reg c.credit)

def state (w : Window) (data : Storage) (c : Request) (lo hi budget : Nat) (s : Bank) :=
  let initial := ((((entry w data c s).set 8 none).set 9 none).set 10 none).set 11 none
  ((((initial.set 12 (reg lo)).set 13 (reg hi)).set 14 (reg budget)).put 15 0).put 24 0

def post (w : Window) (data : Storage) (c : Request) (lo hi : Nat) (m : Memory) : Post := fun ok out exit =>
  ∃ ys, out = args w ys c ∧ exit = m ∧ w.Valid ys ∧ (ok = false → w.mayRefuse) ∧
    Selection w.order (w.read data) lo c.rank hi ok (w.read ys)

abbrev PC (g : Layout p) (pol : RunPolicy) := At p pol g.search.proc 25

def Loop (g : Layout p) (pol : RunPolicy) (w : Window) (m : Memory) (c : Request) (lo hi budget : Nat) (xs : Storage) :=
  ∀ s, PC g pol 9 m (state w xs c lo hi budget s) (post w xs c lo hi m)

def Smaller (g : Layout p) (pol : RunPolicy) (w : Window) (m : Memory) (width : Nat) :=
  ∀ (c : Request) lo hi budget ys, w.Valid ys → Within lo hi c.rank → hi ≤ w.n → budget < UInt64.size →
    hi-lo < width → Loop g pol w m c lo hi budget ys

theorem before (more : PC g pol pc m s (post w ys c lo hi m)) (changed : Edits lo hi (w.read xs) (w.read ys)) :
    PC g pol pc m s (post w xs c lo hi m) := by
  apply more.weaken
  rintro ok out t ⟨zs,fields,mem,live,permit,ranked⟩
  exact ⟨zs,fields,mem,live,permit,ranked.before changed⟩

theorem refused (g : Layout p) (live : w.Valid ys) (may : w.mayRefuse) (edits : Edits lo hi (w.read xs) (w.read ys))
    (held : Prefix (args w ys c) (packed 25 s)) : PC g pol 33 m s (post w xs c lo hi m) :=
  At.finish (g.body.site 33) (args w ys c) held ⟨ys,rfl,rfl,live,fun _ => may,.refused edits⟩

theorem invoke (g : Layout p) (more : Loop g pol w m c c.lo c.hi c.credit xs) :
    Produces p pol (Machine.frame g.search.proc (args w xs c)) m (post w xs c c.lo c.hi m) := by
  refine beginWorker g.body (n := 25) (s := entry w xs c Bank.empty) ?_
    (by simp only [args,Window.childArgs,Window.args,Array.toList_append]; rfl)
  refine At.write (g.body.site 0) 24 0 rfl ?_
  refine At.write (g.body.site 1) 20 c.lo.toUInt64 rfl ?_
  refine At.write (g.body.site 2) 21 c.hi.toUInt64 rfl ?_
  refine At.write (g.body.site 3) 22 c.rank.toUInt64 rfl ?_
  refine At.write (g.body.site 4) 23 c.credit.toUInt64 rfl ?_
  refine At.write (g.body.site 5) 12 c.lo.toUInt64 rfl ?_
  refine At.write (g.body.site 6) 13 c.hi.toUInt64 rfl ?_
  refine At.write (g.body.site 7) 14 c.credit.toUInt64 rfl ?_
  refine At.write (g.body.site 8) 15 0 rfl ?_
  exact At.rebase more rfl

end Search

end ViveProofs.Libraries.Resident
