-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Bounds

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

open Resident.Stable.Scratch (retire fresh grant deny permits size_fresh)
open Resident.KeySort.Planning (identity)
open Resident.Stable (Indices)

theorem drop (site : q.code[pc]? = some (.step (.drop i) y z))
    (s : Tape) (read : liveAt (packed n u) i = .ok s.value)
    (next_ : At p pol q n y (retire s.path m) (Bank.set u i none) P) : At p pol q n pc m u P := by
  refine At.advance site (ok:=true) ?_ next_
  simp [runOp,read,Tape.value,release,retire,Indices.size,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

def Issued (pol : RunPolicy) (m : Memory) (n : Nat) (s : Tape) (out : Memory) :=
  Path.Granted pol m n (some (fresh m n)) out ∧ (fresh m n).Same s.path

theorem issued (h : Acquired v r k pol n m (some t) next_) : Issued pol m n t next_ := by
  cases h with
  | available receipt same _ =>
    refine ⟨?_,?_⟩
    · rwa [receipt.fresh] at receipt
    · rwa [receipt.fresh] at same

theorem rejected (h : Acquired v r k pol n m none next_) : Path.Granted pol m n none next_ := by cases h; assumption

/-- The second allocation starts with the actual first receipt.
    If the second fails, that first owner is retired once. -/
inductive Staged (pol : RunPolicy) (m : Memory) (n w : Nat) : Option Paths → Memory → Prop where
  | noFront (no : Path.Granted pol m n none mem) : Staged pol m n w none mem
  | noBack (a : Issued pol m n t mid) (no : Path.Granted pol mid w none mem) : Staged pol m n w none (retire t.path mem)
  | complete (a : Issued pol m n s.front mid) (b : Issued pol mid w s.back mem) : Staged pol m n w (some s) mem

def can (pol : RunPolicy) (m : Memory) (n : Nat) := n=0 ∨ permits pol m n
def next_ (m : Memory) (n : Nat) := if n=0 then identity m else grant m n

theorem given (h : Path.Granted pol m n (some t) mem) : mem = next_ m n := by
  cases h with
  | empty => rfl
  | full pos _ => simp [next_,show n ≠ 0 by omega]

theorem Staged.success (h : Staged pol m n w out mem) :
    out.isSome = true ↔ can pol m n ∧ can pol (next_ m n) w := by
  cases h with
  | noFront no =>
    have fail := no.success
    simp [can,←fail]
  | noBack a no =>
    have fail := no.success
    rw [given a.1] at fail
    simp [can,←fail]
  | complete a b =>
    have x := a.1.success.mp rfl
    have y := b.1.success.mp rfl
    rw [given a.1] at y
    exact ⟨fun _ => ⟨x,y⟩,fun _ => rfl⟩

theorem Staged.refusal (h : Staged pol m n w none mem) : mem.held = m.held ∧
    (mem.released = m.released ∨ mem.released = m.released.push m.owners) := by
  cases h with
  | noFront no => cases no; exact ⟨rfl,.inl rfl⟩
  | noBack a no =>
    cases no
    have id_ := a.2.id_
    have size := a.2.size
    simp only [fresh] at id_
    rw [size_fresh] at size
    rw [retire,id_,size,given a.1]
    unfold next_
    split <;> simp_all [deny,grant,identity]

def Formed (v : Arena) (x : Interval) (s : Option Paths) := ∀ t, s = some t → Ready v x t
abbrev result (v : Arena) (x : Interval) (s : Option Paths) := s.map (image v x)
def AcquiredBoth (v : Arena) (x : Interval) (pol : RunPolicy) (m : Memory) (n : Nat) (s : Option Paths) (mem : Memory) :=
  Staged pol m n n s mem ∧ Formed v x s

theorem miss (a : Acquired v 0 x.lo pol n m none mem) : AcquiredBoth v x pol m n none mem :=
  ⟨.noFront (rejected a),fun _ bad => by cases bad⟩

theorem undo (a : Acquired v 0 x.lo pol n m (some s) mid) (b : Acquired v 1 x.hi pol n mid none mem) :
    AcquiredBoth v x pol m n none (retire s.path mem) :=
  ⟨.noBack (issued a) (rejected b),fun _ bad => by cases bad⟩

theorem done_ (a : Acquired v 0 x.lo pol n m (some s) mid) (b : Acquired v 1 x.hi pol n mid (some t) mem) :
    AcquiredBoth v x pol m n (some ⟨s,t⟩) mem :=
  ⟨.complete (issued a) (issued b),by
    intro _ eq; cases Option.some.inj eq
    exact ⟨a.next.bound,b.next.bound,fun _ => a.next,fun _ => b.next⟩⟩

end Range

end ViveProofs.Libraries.BTree
