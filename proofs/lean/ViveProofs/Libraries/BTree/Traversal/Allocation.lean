-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Side.Next
import ViveProofs.Libraries.BTree.Traversal.Path.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

open Resident.Stable.Scratch (permits fresh)

inductive Acquired (v : Arena) (r : UInt64) (k : Nat) (pol : RunPolicy) (n : Nat) (m : Memory) : Option Tape → Memory → Prop where
  | available (receipt : Path.Granted pol m n (some path) after_) (same : path.Same out.path)
      (look : Prepared v r out k) : Acquired v r k pol n m (some out) after_
  | unavailable (receipt : Path.Granted pol m n none after_) : Acquired v r k pol n m none after_

theorem Acquired.next (acquired : Acquired v r k pol n m (some t) final_) : Prepared v r t k := by
  cases acquired; assumption

theorem Acquired.path (acquired : Acquired v r k pol n m (some t) final_) : (fresh m n).Same t.path := by
  cases acquired with
  | available h eq _ => rwa [h.fresh] at eq

theorem Acquired.success (acquired : Acquired v r k pol n m t final_) : t.isSome = true ↔ n = 0 ∨ permits pol m n := by
  cases acquired with
  | unavailable h => exact h.success
  | available h _ _ => exact h.success

abbrev stored (v : Arena) (r : UInt64) (k : Nat) (out : Option Tape) := out.map fun _ => Value.word (handleAt v r k).toUInt64

theorem init_ready (path : Indices) (fit : path.size < UInt64.size) :
    Current v r ⟨path,0⟩ (rest r 0 v.n) := Current.empty fit

theorem init_room (path : Indices) (eq : path.size = needed v z) (pos : 0 < v.n) :
    (region v r path.size).space ⟨path,0⟩ z := by
  simp [region,Region.space,eq,needed,depthWords,pos,Nat.mul_comm]

theorem from_root {v : Arena} (h : Shape v z) : Tree v v.root 0 v.n z ∨ (v.root = 0 ∧ 0 = v.n) := by
  rcases h with nil_|tree
  · exact .inr ⟨nil_.1,nil_.2.2.1.symm⟩
  · exact .inl tree

end Traversal

end ViveProofs.Libraries.BTree
