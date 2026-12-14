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
  [.step (.set 37 (.lit 0)) 1 1,
   .step (.len 2 0) 2 2,
   .step (.cmp .le (.reg 2) (.lit 9223372036854775679)) 3 80,
   .step (.bin .add 3 (.reg 2) (.reg 2)) 4 4,
   .step (.call keyAt [] [0, 37, 4] []) 5 80,
   .step (.bin .add 5 (.reg 3) (.lit 256)) 6 6,
   .step (.alloc 1 (.reg 5)) 7 80,
   .step (.set 6 (.lit 0)) 8 8,
   .step (.set 7 (.lit 0)) 9 9,
   .step (.cmp .lt (.reg 6) (.reg 2)) 10 17,
   .step (.store 1 (.reg 6) (.reg 6)) 11 79,
   .step (.clear 8) 12 12,
   .step (.call keyAt [] [0, 6, 8] []) 13 79,
   .step (.bin .xor 9 (.reg 8) (.reg 4)) 14 14,
   .step (.bin .bor 7 (.reg 7) (.reg 9)) 15 15,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 16 16,
   .jump 9,
   .step (.set 10 (.lit 0)) 18 18,
   .step (.set 11 (.reg 2)) 19 19,
   .step (.set 12 (.lit 0)) 20 20,
   .step (.cmp .lt (.reg 12) (.lit 64)) 21 70,
   .step (.bin .shr 13 (.reg 7) (.reg 12)) 22 22,
   .step (.bin .band 14 (.reg 13) (.lit 255)) 23 23,
   .step (.cmp .eq (.reg 14) (.lit 0)) 68 24,
   .step (.set 15 (.lit 0)) 25 25,
   .step (.bin .add 16 (.reg 3) (.reg 15)) 26 26,
   .step (.store 1 (.reg 16) (.lit 0)) 27 79,
   .step (.bin .add 15 (.reg 15) (.lit 1)) 28 28,
   .step (.cmp .le (.lit 256) (.reg 15)) 29 25,
   .step (.set 6 (.lit 0)) 30 30,
   .step (.cmp .lt (.reg 6) (.reg 2)) 31 41,
   .step (.clear 18) 32 32,
   .step (.call keyAt [] [0, 6, 18] []) 33 79,
   .step (.bin .shr 19 (.reg 18) (.reg 12)) 34 34,
   .step (.bin .band 20 (.reg 19) (.lit 255)) 35 35,
   .step (.bin .add 17 (.reg 3) (.reg 20)) 36 36,
   .step (.load 21 1 (.reg 17)) 37 79,
   .step (.bin .add 22 (.reg 21) (.lit 1)) 38 38,
   .step (.store 1 (.reg 17) (.reg 22)) 39 79,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 40 40,
   .jump 30,
   .step (.set 23 (.lit 0)) 42 42,
   .step (.set 15 (.lit 0)) 43 43,
   .step (.bin .add 24 (.reg 3) (.reg 15)) 44 44,
   .step (.load 25 1 (.reg 24)) 45 79,
   .step (.store 1 (.reg 24) (.reg 23)) 46 79,
   .step (.bin .add 23 (.reg 23) (.reg 25)) 47 47,
   .step (.bin .add 15 (.reg 15) (.lit 1)) 48 48,
   .step (.cmp .le (.lit 256) (.reg 15)) 49 43,
   .step (.set 6 (.lit 0)) 50 50,
   .step (.cmp .lt (.reg 6) (.reg 2)) 51 65,
   .step (.bin .add 27 (.reg 10) (.reg 6)) 52 52,
   .step (.load 26 1 (.reg 27)) 53 79,
   .step (.clear 29) 54 54,
   .step (.call keyAt [] [0, 26, 29] []) 55 79,
   .step (.bin .shr 30 (.reg 29) (.reg 12)) 56 56,
   .step (.bin .band 31 (.reg 30) (.lit 255)) 57 57,
   .step (.bin .add 28 (.reg 3) (.reg 31)) 58 58,
   .step (.load 23 1 (.reg 28)) 59 79,
   .step (.bin .add 32 (.reg 11) (.reg 23)) 60 60,
   .step (.store 1 (.reg 32) (.reg 26)) 61 79,
   .step (.bin .add 33 (.reg 23) (.lit 1)) 62 62,
   .step (.store 1 (.reg 28) (.reg 33)) 63 79,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 64 64,
   .jump 50,
   .step (.set 34 (.reg 10)) 66 66,
   .step (.set 10 (.reg 11)) 67 67,
   .step (.set 11 (.reg 34)) 68 68,
   .step (.bin .add 12 (.reg 12) (.lit 8)) 69 69,
   .jump 20,
   .step (.cmp .eq (.reg 10) (.lit 0)) 78 71,
   .step (.set 6 (.lit 0)) 72 72,
   .step (.cmp .lt (.reg 6) (.reg 2)) 73 78,
   .step (.bin .add 36 (.reg 10) (.reg 6)) 74 74,
   .step (.load 35 1 (.reg 36)) 75 79,
   .step (.store 1 (.reg 6) (.reg 35)) 76 79,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 77 77,
   .jump 72,
   .ret true,
   .step (.drop 1) 80 80,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  keyAt : Read.Source p
  body : Body q (code keyAt.callee.name) 36

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let k ← Read.inspect p q 4
  return ⟨k,(← body? q (code k.callee.name) 36).down⟩

def args (v : Rows) (out : Option Indices) : Slots := #[v.slot,out.bind Indices.slot]

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 38

def base (v : Rows) (t : Indices) (s : Bank) :=
  (((s.set 0 v.slot).set 1 t.slot).set 2 (reg v.n)).set 3 (reg (v.n+v.n))

def state (v : Rows) (a b shift : Nat) (t : Indices) (s : Bank) :=
  let init := (base v t s).put 7 (variation (words v) v.n)
  ((init.set 10 (reg a)).set 11 (reg b)).set 12 (reg shift)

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

def iterate (r : Round) (t : Indices) (i : Nat) (s : Bank) := (r.here t s).set 6 (reg i)
def bucket (r : Round) (t : Indices) (k : Nat) (s : Bank) := (r.here t s).set 15 (reg k)

theorem bound (r : Round) (j : Nat) : r.d j < 256 := byte_bound r.low
theorem fit (r : Round) (le : i ≤ r.n) : i < UInt64.size := Nat.lt_of_le_of_lt le r.v.limit
theorem permutes (r : Round) : Plan r.n r.place := destinations r.perm

def EndAt (r : Round) (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post) :=
  ∀ t, r.holds t → r.outputs t r.n → ∀ s, PC p pol q 65 m (r.here t s) P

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
