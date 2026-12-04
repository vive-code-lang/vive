-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Receipts.Chain

/-!
# Appending at the synchronized tail cursor

Allocation prepares an unlinked node. Any number of peer allocations
can run before the holder acquires the lock. When the cursor is
available, the two link writes extend the represented sequence.
-/
namespace Vive.C.Service.Runtime.Receipts

structure Store (α : Type) where
  pool : Pool α := {}
  end_ : Link := .head

def Store.new (s : Store α) (x : Node α) := {s with pool := s.pool.allocate x none}
def Store.attach (s : Store α) (i : Nat) := {s with pool := s.pool.set s.end_ (some i)}
def Store.move (s : Store α) (i : Nat) := {s with end_ := Link.next i}
def Store.append (s : Store α) (x : Node α) := ((s.new x).attach x.address).move x.address

structure Rep (s : Store α) (xs : List (Node α)) : Prop where
  chain : Chain s.pool .head xs s.end_
  unique : (xs.map Node.address).Nodup

structure Ready (s : Store α) (xs : List (Node α)) (x : Node α) : Prop where
  payload : s.pool.value x.address = some x.payload
  null : s.pool.link (.next x.address) = none
  outside : Link.next x.address ≠ s.end_
  fresh : x.address ∉ xs.map Node.address

theorem initial : Rep ({} : Store α) [] := ⟨.nil trivial rfl,by simp⟩

namespace Rep
variable {s : Store α} (valid : Rep s items) {x : Node α}
include valid

theorem prepared (fresh : s.pool.fresh x.address) : Rep (s.new x) items ∧ Ready (s.new x) items x := by
  exact ⟨⟨valid.chain.allocate fresh none,valid.unique⟩,Pool.newValue _,Pool.newLink _,
    (s.pool.outside valid.chain.last_valid.1 fresh).symm,valid.chain.fresh fresh⟩

theorem linked (ok : Ready s items x) : Rep ((s.attach x.address).move x.address) (items ++ [x]) := by
  refine ⟨valid.chain.link ok.payload ok.null ok.outside,?_⟩
  rw [List.map_append]
  refine List.pairwise_append.mpr ⟨valid.unique,by simp,?_⟩
  intro i mem j last eq
  have h : j = x.address := by simpa using last
  exact ok.fresh ((eq.trans h) ▸ mem)

theorem append (fresh : s.pool.fresh x.address) : Rep (s.append x) (items ++ [x]) :=
  (valid.prepared fresh).1.linked (valid.prepared fresh).2

end Rep

def Records (s : Store α) (vals : List α) := ∃ xs, Rep s xs ∧ xs.map Node.payload = vals

theorem Records.initial : Records ({} : Store α) [] := ⟨[],Receipts.initial,rfl⟩

theorem Records.append {s : Store α} (prior : Records s xs) (fresh : s.pool.fresh i) (value : α) :
    Records (s.append ⟨i,value⟩) (xs ++ [value]) := by
  obtain ⟨items,r,rfl⟩ := prior
  exact ⟨_,r.append fresh,by simp⟩

end Vive.C.Service.Runtime.Receipts
