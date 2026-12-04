-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.WordPlanner.Runs.Code
import ViveProofs.Libraries.Resident.KeySort.Planning.Memory

namespace ViveProofs.Libraries.Resident.Cached.WordPlanner

open Vive.Core Reference Library IndexedSort

namespace Merge

open KeySort (Rows)
open Stable (Indices Pair Run Progress)
open Stable.NaturalRun (position Chain)
open Radix (words IsWord)

def code (keyAt : String) : List Instr :=
  [.step (.set 16 (.reg 1)) 1 1,
   .step (.set 17 (.reg 2)) 2 2,
   .step (.set 18 (.reg 3)) 3 3,
   .step (.set 19 (.reg 4)) 4 4,
   .step (.alloc 5 (.reg 2)) 5 39,
   .step (.set 8 (.lit 0)) 6 6,
   .step (.set 9 (.lit 0)) 7 7,
   .step (.set 10 (.lit 0)) 8 8,
   .step (.bin .sub 11 (.reg 1) (.lit 1)) 9 9,
   .step (.bin .sub 12 (.reg 2) (.lit 1)) 10 10,
   .step (.bin .sub 13 (.reg 2) (.reg 1)) 11 11,
   .step (.cmp .lt (.reg 10) (.reg 2)) 12 37,
   .step (.cmp .eq (.reg 3) (.lit 0)) 13 15,
   .step (.set 14 (.reg 8)) 14 14,
   .jump 16,
   .step (.bin .sub 14 (.reg 11) (.reg 8)) 16 16,
   .step (.cmp .eq (.reg 4) (.lit 0)) 17 19,
   .step (.bin .add 15 (.reg 1) (.reg 9)) 18 18,
   .jump 20,
   .step (.bin .sub 15 (.reg 12) (.reg 9)) 20 20,
   .step (.cmp .eq (.reg 8) (.reg 1)) 30 21,
   .step (.cmp .eq (.reg 9) (.reg 13)) 33 22,
   .step (.call keyAt [] [0, 14, 6] []) 23 38,
   .step (.call keyAt [] [0, 15, 7] []) 24 38,
   .step (.cmp .le (.reg 6) (.reg 7)) 25 28,
   .step (.drop 6) 26 26,
   .step (.drop 7) 27 27,
   .jump 33,
   .step (.drop 6) 29 29,
   .step (.drop 7) 30 30,
   .step (.store 5 (.reg 10) (.reg 15)) 31 38,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 32 32,
   .jump 35,
   .step (.store 5 (.reg 10) (.reg 14)) 34 38,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 35 35,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 36 36,
   .jump 11,
   .ret true,
   .step (.drop 5) 39 39,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  keyAt : Radix.Read.Source p
  body : Body q (code keyAt.callee.name) 14

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let k ← Radix.Read.inspect p q 22
  return ⟨k,(← body? q (code k.callee.name) 14).down⟩

def args (v : Rows) (mid : Nat) (l r : Bool) (out : Option Indices) :=
  #[v.slot,reg mid,reg v.n,reg (Runs.flag l),reg (Runs.flag r),out.bind Indices.slot]

structure Data where
  v : Rows
  key : IsWord v
  mid : Nat
  low : 0 < mid
  high : mid < v.n
  l : Bool
  r : Bool
  left : Chain v.order v.values l 0 mid
  right : Chain v.order v.values r mid v.n

theorem sub_ {i j : Nat} (le : j ≤ i) : i.toUInt64 - j.toUInt64 = (i-j).toUInt64 := by
  have eq : i = i-j+j := by omega
  calc
    _ = (i-j+j).toUInt64 - j.toUInt64 := congrArg (fun k : Nat => k.toUInt64 - j.toUInt64) eq
    _ = _ := by simp

namespace Data

variable (d : Data)
abbrev n := d.v.n
abbrev fit := d.v.limit
def ix (i : Nat) := if i < d.mid then position 0 d.mid d.l i else position d.mid d.n d.r i

theorem pair : Pair d.v.positions d.ix 0 d.mid d.n := by
  have a := Stable.NaturalRun.order d.left
  have b := Stable.NaturalRun.order d.right
  exact ⟨Nat.zero_le _,Nat.le_of_lt d.high,a.congr (fun i low => by simp [ix,low.2]),
    b.congr (fun i low => by simp [ix,Nat.not_lt.mpr low.1])⟩

theorem left_pos (low : i < d.mid) : d.ix i < d.mid := (d.pair.left.from_ _ ⟨Nat.zero_le _,low⟩).2
theorem right_pos (low : d.mid ≤ j) (high : j < d.n) : d.mid ≤ d.ix j ∧ d.ix j < d.n := d.pair.right.from_ _ ⟨low,high⟩

def lpos (i : Nat) := if d.l then (d.mid-1).toUInt64 - i.toUInt64 else i.toUInt64
def rpos (j : Nat) := if d.r then (d.n-1).toUInt64 - (j-d.mid).toUInt64 else j.toUInt64

theorem lpos_ok (lt : i < d.mid) : d.lpos i = (d.ix i).toUInt64 := by
  simp only [ix,if_pos lt,lpos,position,Nat.sub_zero]
  split
  · exact sub_ (by omega)
  · rfl

theorem rpos_ok (low : d.mid ≤ j) (lt : j < d.n) : d.rpos j = (d.ix j).toUInt64 := by
  simp only [ix,if_neg (Nat.not_lt.mpr low),rpos,position]
  split
  · exact sub_ (by omega)
  · rfl

abbrev params := args d.v d.mid d.l d.r
def slots (out : Option Indices) (s : Bank) :=
  let s := ((s.set 0 d.v.slot).set 1 (reg d.mid)).set 2 (reg d.n)
  ((s.set 3 (reg (Runs.flag d.l))).set 4 (reg (Runs.flag d.r))).set 5 (out.bind Indices.slot)

def state (t : Indices) (i j k : Nat) (s : Bank) :=
  let started := (((d.slots t s).set 8 (reg i)).set 9 (reg (j-d.mid))).set 10 (reg k)
  ((started.set 11 (reg (d.mid-1))).set 12 (reg (d.n-1))).set 13 (reg (d.n-d.mid))

def loc (t : Indices) (i j k : Nat) (s : Bank) := (d.state t i j k s).put 14 (d.lpos i)
def atBoth (t : Indices) (i j k : Nat) (s : Bank) := (d.loc t i j k s).put 15 (d.rpos j)
def ready (t : Indices) (i j k : Nat) (s : Bank) := ((d.state t i j k s).set 14 (reg (d.ix i))).set 15 (reg (d.ix j))

abbrev valid (t : Indices) := Progress d.v.positions d.ix t.map 0 d.mid d.n

end Data

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 20
def Next (d : Data) (p : Checked) (pol : RunPolicy) (q : CheckedProc) (orig : Indices) (m : Memory) (k : Nat) (P : Post) :=
  ∀ t, orig.Same t → ∀ i j, d.valid t i j k → ∀ s, PC p pol q 11 m (d.state t i j k s) P

end Merge

end ViveProofs.Libraries.Resident.Cached.WordPlanner
