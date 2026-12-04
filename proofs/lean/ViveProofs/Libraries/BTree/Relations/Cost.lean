-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Model
import ViveProofs.Libraries.BTree.Edge.Map

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

open Resident.Stable.Scratch (fresh retire)
open Resident.Stable (Indices)

def number := Edge.flag
def val (b : Bool) := Value.word (number b)
abbrev wordOf (b : Option Bool) := b.map val
abbrev answer (p : Prop) (b : Bool) := b = true ↔ p
def decided (p : Prop) (b : Option Bool) := ∀ c, b = some c → answer p c

theorem decided_none : decided p none := fun _ h => by contradiction
theorem decided_some (h : answer p b) : decided p (some b) := fun _ eq => Option.some.inj eq ▸ h

def path (v : Arena) (i : Nat) (s : Tape) := Cursor.image v 0 i s
def count_ (v : Arena) (i : Nat) := v.n - i
theorem left_fit (v : Arena) (i : Nat) : count_ v i < UInt64.size := Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.fit
theorem live_of (h : count_ v i ≠ 0) : i < v.n := by unfold count_ at h; omega
theorem spent_of (h : count_ v i = 0) : v.n ≤ i := by unfold count_ at h; omega
theorem decrement {v : Arena} (h : i < v.n) :
    (count_ v i).toUInt64 - 1 = (count_ v (i+1)).toUInt64 := by
  unfold count_
  rw [show v.n-(i+1)=v.n-i-1 by omega]
  have nz : 1 ≤ v.n-i := by omega
  exact Library.word_sub nz

theorem sameRetire (same : Indices.Same x y) : retire y mem = retire x mem := by simp [retire,same.id_,same.size]

theorem dropPath (site : q.code[pc]? = some (.step (.drop i) y z))
    (v : Arena) (k : Nat) (t : Tape) (read : liveAt (packed n u) i = .ok (path v k t))
    (next_ : At p pol q n y (retire t.path m) (Bank.set u i none) P) : At p pol q n pc m u P := by
  refine At.advance site (ok:=true) ?_ next_
  simp [runOp,read,path,Cursor.image,Tape.value,release,retire,Indices.size,bind,pure,Except.bind,Except.pure,
    Keys.packed_set,-Array.set!_eq_setIfInBounds]

/-- Request a traversal stack for each width in order. On either exit,
    retire the issued paths in reverse order. -/
inductive Bill (pol : RunPolicy) : Memory → List Nat → Bool → Memory → Prop where
  | done : Bill pol m [] true m
  | denied (receipt : Path.Granted pol m n none mem) : Bill pol m (n::ns) false mem
  | spent (got : Path.Granted pol m n (some (fresh m n)) mid) (rest : Bill pol mid ns ok mem) :
      Bill pol m (n::ns) ok (retire (fresh m n) mem)

theorem Bill.take (got : Acquired v r i pol n m (some t) mid) (rest : Bill pol mid ns ok mem) :
    Bill pol m (n::ns) ok (retire t.path mem) := by
  rw [sameRetire got.path]
  exact .spent (Range.issued got).1 rest

abbrev firstWidth (t : Trees) := needed t.a t.depthA
abbrev secondWidth (t : Trees) := needed t.b t.depthB

end Relations

end ViveProofs.Libraries.BTree
