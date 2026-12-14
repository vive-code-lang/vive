-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Workers.Gather
import ViveProofs.Libraries.Resident.Workers.Partition

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Search

def code (leaf partition gather search partitionAt insertion : String) : List Instr :=
  [.step (.set 20 (.lit 0)) 1 1,
   .step (.set 12 (.reg 4)) 2 2,
   .step (.set 13 (.reg 5)) 3 3,
   .step (.set 14 (.reg 7)) 4 4,
   .step (.set 15 (.lit 0)) 5 5,
   .step (.bin .sub 16 (.reg 13) (.reg 12)) 6 6,
   .step (.call leaf [] [16] []) 7 9,
   .step (.call insertion [] [0, 1, 2, 3, 12, 13, 20, 11] []) 8 31,
   .jump 30,
   .step (.cmp .le (.reg 16) (.reg 14)) 10 13,
   .step (.bin .sub 14 (.reg 14) (.reg 16)) 11 11,
   .step (.call partition [] [0, 1, 2, 3, 12, 13, 8, 9] []) 12 31,
   .jump 21,
   .step (.set 14 (.lit 0)) 14 14,
   .step (.call gather [] [0, 1, 2, 3, 12, 13, 10] []) 15 31,
   .step (.bin .sub 18 (.reg 10) (.reg 12)) 16 16,
   .step (.bin .shr 19 (.reg 18) (.lit 1)) 17 17,
   .step (.bin .add 17 (.reg 19) (.reg 12)) 18 18,
   .step (.call search [] [0, 1, 2, 3, 12, 10, 17, 15] []) 19 31,
   .step (.call partitionAt [] [0, 1, 2, 3, 12, 13, 17, 8, 9] []) 20 31,
   .step (.drop 10) 21 21,
   .step (.cmp .lt (.reg 6) (.reg 8)) 22 24,
   .step (.set 13 (.reg 8)) 23 23,
   .jump 27,
   .step (.cmp .lt (.reg 6) (.reg 9)) 25 26,
   .jump 30,
   .step (.set 12 (.reg 9)) 27 27,
   .step (.drop 8) 28 28,
   .step (.drop 9) 29 29,
   .jump 5,
   .ret true,
   .ret false]

structure Layout (p : Checked) where
  engine : Engine p
  search : Target p
  gather : Target p
  body : Body search.proc
    (code engine.tuning.leaf.name engine.partition.name gather.name search.name engine.partitionAt.name engine.insertion.name) 13
  grouping : Body gather.proc (Gather.code engine.insertion.name engine.swapAt.name) 8

def inspect [DecidableEq Instr] (search : Target p) : Option (Layout p) := do
  let leaf ← target p search.proc 6
  let insertion ← target p search.proc 7
  let partition ← target p search.proc 11
  let gather ← target p search.proc 14
  let engine ← engine? p leaf insertion partition
  let grouping ← body? gather.proc (Gather.code engine.insertion.name engine.swapAt.name) 8
  let body ← body? search.proc
    (code engine.tuning.leaf.name engine.partition.name gather.name search.name engine.partitionAt.name engine.insertion.name) 13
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
  ((((initial.set 12 (reg lo)).set 13 (reg hi)).set 14 (reg budget)).put 15 0).put 20 0

def post (w : Window) (data : Storage) (c : Request) (lo hi : Nat) (m : Memory) : Post := fun ok out exit =>
  ∃ ys, out = args w ys c ∧ exit = m ∧ w.Valid ys ∧ (ok = false → w.mayRefuse) ∧
    Selection w.order (w.read data) lo c.rank hi ok (w.read ys)

abbrev PC (g : Layout p) (pol : RunPolicy) := At p pol g.search.proc 21

def Loop (g : Layout p) (pol : RunPolicy) (w : Window) (m : Memory) (c : Request) (lo hi budget : Nat) (xs : Storage) :=
  ∀ s, PC g pol 5 m (state w xs c lo hi budget s) (post w xs c lo hi m)

def Smaller (g : Layout p) (pol : RunPolicy) (w : Window) (m : Memory) (width : Nat) :=
  ∀ (c : Request) lo hi budget ys, w.Valid ys → Within lo hi c.rank → hi ≤ w.n → budget < UInt64.size →
    hi-lo < width → Loop g pol w m c lo hi budget ys

theorem before (more : PC g pol pc m s (post w ys c lo hi m)) (changed : Edits lo hi (w.read xs) (w.read ys)) :
    PC g pol pc m s (post w xs c lo hi m) := by
  apply more.weaken
  rintro ok out t ⟨zs,fields,mem,live,permit,ranked⟩
  exact ⟨zs,fields,mem,live,permit,ranked.before changed⟩

theorem refused (g : Layout p) (live : w.Valid ys) (may : w.mayRefuse) (edits : Edits lo hi (w.read xs) (w.read ys))
    (held : Prefix (args w ys c) (packed 21 s)) : PC g pol 31 m s (post w xs c lo hi m) :=
  At.finish (g.body.site 31) (args w ys c) held ⟨ys,rfl,rfl,live,fun _ => may,.refused edits⟩

theorem invoke (g : Layout p) (more : Loop g pol w m c c.lo c.hi c.credit xs) :
    Produces p pol (Machine.frame g.search.proc (args w xs c)) m (post w xs c c.lo c.hi m) := by
  refine beginWorker g.body (n := 21) (s := entry w xs c Bank.empty) ?_
    (by simp only [args,Window.childArgs,Window.args,Array.toList_append]; rfl)
  refine At.set (g.body.site 0) 0 rfl ?_
  refine At.set (g.body.site 1) c.lo.toUInt64 rfl ?_
  refine At.set (g.body.site 2) c.hi.toUInt64 rfl ?_
  refine At.set (g.body.site 3) c.credit.toUInt64 rfl ?_
  refine At.set (g.body.site 4) 0 rfl ?_
  exact At.rebase more rfl

end Search

end ViveProofs.Libraries.Resident
