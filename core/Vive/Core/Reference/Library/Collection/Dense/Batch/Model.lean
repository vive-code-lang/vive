-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Model
import Vive.Core.Reference.Library.Collection.Capacity.Model
import Vive.Core.Reference.Primitive

/-! A slice names a window in a backing array. Only its residents
    can appear in the destination, irrespective of the backing extent. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Batch
open Machine
structure Request extends Boundary.Slice where
  cap : Nat
  items : Array Value
  fit : cap < 2^64
  valid : items.size ≤ cap
namespace Request
variable (r : Request)
abbrev n := r.data.size
def row : Cloning.Repeat.Request := ⟨r.toSlice,1⟩
def copied := r.row.row.toArray
def args (cap : Nat) (items : Array Value) : Slots :=
  #[some (.buffer cap items), some (Store.slice r.data)]
def call (ok : Bool) (cap : Nat) (xs : Array Value) (m : Memory) (k : Nat := 0) : Adapter.Call :=
  ⟨r.args r.cap r.items,r.mem,r.policy,k,ok,r.args cap xs,m⟩
def reserve : Capacity.Request .vector where
  source := ⟨r.cap,r.items⟩
  valid := ⟨r.valid,by change r.cap ≤ 2^64-1; have := r.fit; omega⟩
  n := r.n.toUInt64
  policy := r.policy
  mem := r.mem
def space := Capacity.result r.reserve (.reserve false)
def extend := r.call r.space.ok r.space.cap (if r.space.ok then r.items ++ r.copied else r.items) r.space.mem

theorem room (h : r.space.ok) : r.items.size + r.n ≤ r.space.cap := by
  have allowed := (Capacity.granted r.reserve h).1
  have enough := Capacity.enough r.reserve false
  change r.items.size + r.n.toUInt64.toNat ≤ _ at enough
  rw [←allowed,UInt64.toNat_ofNat_of_lt' r.fits] at enough
  exact enough

theorem append {cap : Nat} (view : liveAt s src = .ok (Store.slice r.data))
    (root : liveAt s dst = .ok (.buffer cap live)) (h : live.size + r.n ≤ cap) :
    runOp r.policy s m (.appendSlice dst src) = .ok ⟨true,s.set! dst (some (.buffer cap (live ++ r.copied))),m⟩ := by
  rw [appendSlice_at root view,Store.unpack,if_pos h]
  have material : IndexedBuffer.materialize r.data = r.copied := r.row.material
  rw [material]

theorem overwrite {cap : Nat} (view : liveAt s src = .ok (Store.slice r.data))
    (root : liveAt s dst = .ok (.buffer cap r.items))
    (first : readArg s a = .ok i) (stop : readArg s b = .ok j)
    (span : j.toNat = i.toNat + r.n) (within : j.toNat ≤ r.items.size) :
    runOp r.policy s r.mem (.copyFromSlice dst a b src) =
      .ok ⟨true,s.set! dst (some (.buffer cap (r.items.extract 0 i.toNat ++
        r.copied ++ r.items.extract j.toNat r.items.size))),r.mem⟩ := by
  have ok : i.toNat ≤ j.toNat ∧ j.toNat ≤ r.items.size ∧ j.toNat - i.toNat = r.data.size := by
    unfold n at span; omega
  have material : IndexedBuffer.materialize r.data = r.copied := r.row.material
  rw [copyFromSlice_at root view first stop,Store.unpack,if_pos ok,material]

end Request
end Vive.Core.Reference.Library.Collection.Dense.Batch
