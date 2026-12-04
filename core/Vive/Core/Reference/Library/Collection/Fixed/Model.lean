-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Append.Model

/-! A fixed-width row table contains all initialized residents in
    row-major order. Its separate row count supports zero-width
    arrays, whose residents occupy an empty slice. -/
namespace Vive.Core.Reference.Library.Collection

namespace Fixed

open Dense (Buffer box owned)
def width (n : UInt64) := Value.record [.word n]
def array (v : Buffer) := Value.record [box v]
def witness (n : UInt64) : Option Value := some (.reference (width n))
structure Table where
  cells : Buffer
  width : UInt64
  count : UInt64
namespace Table
variable {r : Table}
def value (r : Table) := Value.record [box r.cells,Fixed.width r.width,.word r.count]
def view (r : Table) : Option Value := some (.reference r.value)
structure Valid (r : Table) : Prop where
  allocation : Dense.Valid r.cells
  length : r.count.toNat*r.width.toNat=r.cells.len
def capacity (r : Table) := if r.width=0 then 2^64-1 else r.cells.cap/r.width.toNat
def first (r : Table) (n : Nat) := n*r.width.toNat
def position (r : Table) (n : Nat) := Value.slice r.cells.items (r.first n) (r.first (n+1))
def part (r : Table) (n : UInt64) := if n.toNat<r.count.toNat then some (r.position n.toNat) else none
theorem Valid.bound (v : r.Valid) (h : n < r.count.toNat) :
    r.first n + r.width.toNat ≤ r.cells.len := by
  rw [←v.length]
  simpa [first,Nat.add_mul] using Nat.mul_le_mul_right r.width.toNat (show n+1 ≤ r.count.toNat from h)
theorem Valid.hasCapacity (v : r.Valid) : r.count.toNat ≤ r.capacity := by
  unfold capacity; split
  · have := r.count.toNat_lt
    omega
  · rename_i h
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (fun e => h (UInt64.toNat_inj.mp e)))).mpr (by rw [v.length]; exact v.allocation.1)
end Table

structure Input (α : Type) where
  data : α
  policy : RunPolicy
  mem : Memory
def Input.call (r : Input α) (args : Slots) (ok : Bool) (out : Slots) : Adapter.Call := ⟨args,r.mem,r.policy,0,ok,out,r.mem⟩
def Input.output (r : Input α) (frame : Option Value → Slots) (out : Option Value) := r.call (frame none) out.isSome (frame out)
namespace Width
def bit (odd : Bool) : Nat := if odd then 1 else 0
def allowed (n : UInt64) := 0<n.toNat ∧ n.toNat<2^63
instance (n) : Decidable (allowed n) := by unfold allowed; infer_instance
def next (odd : Bool) (n : UInt64) := if allowed n then some (2*n.toNat+bit odd).toUInt64 else none
theorem exact {value : UInt64} (h : next odd n=some value) : allowed n ∧ value.toNat=2*n.toNat+bit odd := by
  unfold next at h
  split at h
  · cases Option.some.inj h
    rename_i yes
    refine ⟨yes,UInt64.toNat_ofNat_of_lt' ?_⟩
    change 2*n.toNat+bit odd<2^64
    have := yes.2
    cases odd <;> unfold bit <;> simp <;> omega
  · contradiction
def start (one : Bool) (r : Input Unit) := r.output (fun w => #[w]) (some (width (bit one).toUInt64))
def arguments (r : Input UInt64) (v : Option Value) := #[witness r.data,v]
def read (r : Input UInt64) := r.output (arguments r) (word r.data)
def build (odd : Bool) (r : Input UInt64) := r.output (arguments r) ((next odd r.data).map width)
end Width

structure ArrayInput where
  size : UInt64
  vector : Buffer
  valid : Dense.Valid vector
def arrange (r : Input ArrayInput) :=
  let args := #[witness r.data.size,owned r.data.vector,none]
  let ok := r.data.vector.len == r.data.size.toNat
  r.call args ok (if ok then #[witness r.data.size,none,some (array r.data.vector)] else args)
def unwrap (r : Input Buffer) := r.call #[some (array r.data),none] true #[none,owned r.data]
abbrev Source := {r : Table // r.Valid}
def observe (f : Table → Option Value) (r : Input Source) := r.output (fun out => #[r.data.val.view,out]) (f r.data.val)
def count := observe fun r => word r.count
def stride := observe fun r => witness r.width
def capacity := observe fun r => word r.capacity.toUInt64
def flatten (r : Input Source) := r.call #[some r.data.val.value,none] true #[none,owned r.data.val.cells]
def row (r : Input (Source × UInt64)) :=
  let t := r.data.1.val
  let i := r.data.2
  r.output (fun out => #[t.view,word i,out]) (t.part i)

end Fixed

end Vive.Core.Reference.Library.Collection
