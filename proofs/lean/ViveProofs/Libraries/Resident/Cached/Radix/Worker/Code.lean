-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Storage
import ViveProofs.Libraries.Resident.Cached.Radix.Read
import ViveProofs.Libraries.Resident.Stable.Worker.Memory

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Vive.Core Reference Library IndexedSort

namespace Worker

open Stable (Indices Plan IndexMap)
open KeySort (Rows)

def code (keyAt : String) : List Instr :=
  [.step (.set 21 (.lit 0)) 1 1,
   .step (.len 4 0) 2 2,
   .step (.cmp .le (.reg 4) (.lit 9223372036854775679)) 3 82,
   .step (.bin .add 5 (.reg 4) (.reg 4)) 4 4,
   .step (.bin .add 6 (.reg 5) (.lit 256)) 5 5,
   .step (.call keyAt [] [0, 21, 8] []) 6 82,
   .step (.set 7 (.reg 8)) 7 7,
   .step (.clear 8) 8 8,
   .step (.alloc 1 (.reg 6)) 9 82,
   .step (.set 9 (.lit 0)) 10 10,
   .step (.set 10 (.lit 0)) 11 11,
   .step (.cmp .lt (.reg 9) (.reg 4)) 12 19,
   .step (.store 1 (.reg 9) (.reg 9)) 13 81,
   .step (.call keyAt [] [0, 9, 2] []) 14 81,
   .step (.bin .xor 11 (.reg 2) (.reg 7)) 15 15,
   .step (.drop 2) 16 16,
   .step (.bin .bor 10 (.reg 10) (.reg 11)) 17 17,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 18 18,
   .jump 11,
   .step (.set 12 (.lit 0)) 20 20,
   .step (.set 13 (.reg 4)) 21 21,
   .step (.set 14 (.lit 0)) 22 22,
   .step (.cmp .lt (.reg 14) (.lit 64)) 23 72,
   .step (.bin .shr 16 (.reg 10) (.reg 14)) 24 24,
   .step (.bin .band 15 (.reg 16) (.lit 255)) 25 25,
   .step (.cmp .eq (.reg 15) (.lit 0)) 70 26,
   .step (.set 15 (.lit 0)) 27 27,
   .step (.bin .add 17 (.reg 5) (.reg 15)) 28 28,
   .step (.store 1 (.reg 17) (.lit 0)) 29 81,
   .step (.bin .add 15 (.reg 15) (.lit 1)) 30 30,
   .step (.cmp .le (.lit 256) (.reg 15)) 31 27,
   .step (.set 9 (.lit 0)) 32 32,
   .step (.cmp .lt (.reg 9) (.reg 4)) 33 43,
   .step (.call keyAt [] [0, 9, 2] []) 34 81,
   .step (.bin .shr 15 (.reg 2) (.reg 14)) 35 35,
   .step (.drop 2) 36 36,
   .step (.bin .band 15 (.reg 15) (.lit 255)) 37 37,
   .step (.bin .add 17 (.reg 5) (.reg 15)) 38 38,
   .step (.load 18 1 (.reg 17)) 39 81,
   .step (.bin .add 18 (.reg 18) (.lit 1)) 40 40,
   .step (.store 1 (.reg 17) (.reg 18)) 41 81,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 42 42,
   .jump 32,
   .step (.set 15 (.lit 0)) 44 44,
   .step (.set 19 (.lit 0)) 45 45,
   .step (.bin .add 17 (.reg 5) (.reg 15)) 46 46,
   .step (.load 18 1 (.reg 17)) 47 81,
   .step (.store 1 (.reg 17) (.reg 19)) 48 81,
   .step (.bin .add 19 (.reg 19) (.reg 18)) 49 49,
   .step (.bin .add 15 (.reg 15) (.lit 1)) 50 50,
   .step (.cmp .le (.lit 256) (.reg 15)) 51 45,
   .step (.set 9 (.lit 0)) 52 52,
   .step (.cmp .lt (.reg 9) (.reg 4)) 53 67,
   .step (.bin .add 20 (.reg 12) (.reg 9)) 54 54,
   .step (.load 3 1 (.reg 20)) 55 81,
   .step (.call keyAt [] [0, 3, 2] []) 56 81,
   .step (.bin .shr 15 (.reg 2) (.reg 14)) 57 57,
   .step (.drop 2) 58 58,
   .step (.bin .band 15 (.reg 15) (.lit 255)) 59 59,
   .step (.bin .add 17 (.reg 5) (.reg 15)) 60 60,
   .step (.load 19 1 (.reg 17)) 61 81,
   .step (.bin .add 20 (.reg 13) (.reg 19)) 62 62,
   .step (.store 1 (.reg 20) (.reg 3)) 63 81,
   .step (.bin .add 19 (.reg 19) (.lit 1)) 64 64,
   .step (.store 1 (.reg 17) (.reg 19)) 65 81,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 66 66,
   .jump 52,
   .step (.set 20 (.reg 13)) 68 68,
   .step (.set 13 (.reg 12)) 69 69,
   .step (.set 12 (.reg 20)) 70 70,
   .step (.bin .add 14 (.reg 14) (.lit 8)) 71 71,
   .jump 22,
   .step (.cmp .eq (.reg 12) (.lit 0)) 80 73,
   .step (.set 9 (.lit 0)) 74 74,
   .step (.cmp .lt (.reg 9) (.reg 4)) 75 80,
   .step (.bin .add 20 (.reg 12) (.reg 9)) 76 76,
   .step (.load 3 1 (.reg 20)) 77 81,
   .step (.store 1 (.reg 9) (.reg 3)) 78 81,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 79 79,
   .jump 74,
   .ret true,
   .step (.drop 1) 82 82,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  keyAt : Read.Source p
  body : Body q (code keyAt.callee.name) 20

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let k ← Read.inspect p q 5
  return ⟨k,(← body? q (code k.callee.name) 20).down⟩

def args (v : Rows) (out : Option Indices) : Slots := #[v.slot,out.bind Indices.slot]

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 22

def base (v : Rows) (t : Indices) (s : Bank) :=
  (((s.set 0 v.slot).set 1 t.slot).set 4 (reg v.n)).set 5 (reg (v.n+v.n))

def state (v : Rows) (a b shift : Nat) (t : Indices) (s : Bank) :=
  let init := (base v t s).put 10 (variation (words v) v.n)
  ((init.set 12 (reg a)).set 13 (reg b)).set 14 (reg shift)

/-- A nonconstant byte pass keeps one index region fixed while writing
    the other. Both regions are in the same owner as the histogram. -/
structure Round where
  v : Rows
  width : supported v.n
  key : IsWord v
  a : Nat
  b : Nat
  orig : Indices
  src : IndexMap
  shift : Nat
  low : shift < 64
  perm : Plan v.n src

namespace Round

abbrev n (r : Round) := r.v.n
abbrev d (r : Round) := digit (words r.v) r.shift
abbrev here (r : Round) := state r.v r.a r.b r.shift
abbrev holds (r : Round) (t : Indices) := Arena r.n r.a r.b r.orig t r.src
abbrev bins (r : Round) := r.n+r.n
abbrev cursors (r : Round) (t : Indices) (i : Nat) := Holds t r.bins 256 (cursor r.d r.n r.src i)
abbrev place (r : Round) := destination r.d r.n r.src
def outputs (r : Round) (t : Indices) (i : Nat) := ∀ k, k < i → chunk t r.b (r.place k) = r.src k

def iterate (r : Round) (t : Indices) (i : Nat) (s : Bank) := (r.here t s).set 9 (reg i)
def bucket (r : Round) (t : Indices) (k : Nat) (s : Bank) := (r.here t s).set 15 (reg k)

theorem bound (r : Round) (j : Nat) : r.d j < 256 := byte_bound r.low
theorem fit (r : Round) (le : i ≤ r.n) : i < UInt64.size := Nat.lt_of_le_of_lt le r.v.limit
theorem permutes (r : Round) : Plan r.n r.place := destinations r.perm

def EndAt (r : Round) (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post) :=
  ∀ t, r.holds t → r.outputs t r.n → ∀ s, PC p pol q 67 m (r.here t s) P

end Round

theorem shifting (x : UInt64) (k : Nat) : x >>> (k.toUInt64 % 64) = x >>> k.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_shiftRight,UInt64.toNat_mod]

theorem byte_reg (shift : Nat) (x : UInt64) : x >>> shift.toUInt64 &&& 255 = (byte shift x).toUInt64 := by
  simp only [byte,UInt64.ofNat_toNat]

theorem load (site : q.code[pc]? = some (.step (.load dst owner pos) y z))
    (t : Indices) (source : liveAt (packed n s) owner = .ok (.owner t.id_ t.table))
    (read : readArg (packed n s) pos = .ok i.toUInt64) (low : i < t.size) (fit : i < UInt64.size)
    (cell : t.map i = j) (more : At p pol q n y m (Bank.set s dst (reg j)) P) : At p pol q n pc m s P := by
  subst j
  exact Indices.load site t source read low fit more

end Worker

end ViveProofs.Libraries.Resident.Cached.Radix
