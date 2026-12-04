-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model
import Vive.Core.Reference.Library.Collection.Octets.Data
import Vive.Core.Reference.Library.Collection.Laws.Construction.Text
import Vive.Core.Reference.Library.Adapter.Cases

/-! Copying a byte view constructs a dense resident sequence in
    order. A byte vector distinguishes its aligned allocation
    from the requested logical capacity. -/
namespace Vive.Core.Reference.Library.ByteCopy

open Collection.Construction.Text (alignUp)
inductive Mode where | zero | buffer | vector deriving DecidableEq
structure Request where
  view : ByteView
  sized : Bytes.sized view
  mem : Memory
  policy : RunPolicy
abbrev Request.len (r : Request) := r.view.length
def Request.count (r : Request) := r.len.toUInt64
def Mode.arg (k : Mode) (r : Request) := if k=.zero then Value.word r.count else .byteView r.view
def Mode.bytes (k : Mode) (r : Request) := if k=.zero then fun _ => 0 else Bytes.byte r.mem r.view
def Mode.capacity (k : Mode) (r : Request) := if k=.vector then alignUp r.len else r.len
def Mode.accepts (k : Mode) (r : Request) := k≠.vector ∨ r.len≤Collection.Construction.Text.max
instance (k r) : Decidable (Mode.accepts k r) := inferInstanceAs (Decidable (_ ∨ _))
def pack (f : Nat → UInt8) (n : Nat) := ((List.range n).map (Value.octet ∘ f)).toArray
@[simp] theorem extent (f n) : (pack f n).size=n := by simp [pack]
theorem advance (f n) : pack f (n+1)=(pack f n).push (.octet (f n)) := by simp [pack,List.range_succ]
theorem element (h : i<n) : (pack f n)[i]?=some (.octet (f i)) := by simp [pack,h]
theorem valid (f n) : Collection.Octets.Valid (pack f n).toSubarray := by
  have eq : pack f n=(((List.range n).map f).toArray.map Value.octet) := by simp [pack,List.map_map]
  rw [eq]; exact Collection.Octets.encoded _
theorem zeros (n) : pack (fun _ => 0) n = Array.replicate n (.octet 0) := by
  ext i <;> simp [pack]

def Mode.items (k : Mode) (r : Request) (n : Nat) := pack (k.bytes r) n
def Mode.prefix_ (k : Mode) (r : Request) (n : Nat) := Value.buffer (k.capacity r) (k.items r n)
def Mode.out (k : Mode) (r : Request) :=
  let b := k.prefix_ r r.len
  if k=.vector then Value.record [b,.word r.count] else b
def Mode.result (k : Mode) (r : Request) :=
  if k.accepts r then Reference.request r.policy r.mem (k.capacity r) else (false,r.mem)
def args (k : Mode) (r : Request) (out : Option Value) := #[some (k.arg r),out]
def spec (k : Mode) (r : Request) : Adapter.Call :=
  let (ok,m) := k.result r
  ⟨args k r none,r.mem,r.policy,r.len,ok,args k r (if ok then some (k.out r) else none),m⟩
theorem enough (k : Mode) (r : Request) : r.len ≤ k.capacity r := by
  unfold Mode.capacity; split
  · exact (Collection.Construction.Text.least _).1
  · exact Nat.le_refl _
theorem regions (k : Mode) (r : Request) : (k.result r).2.regions=r.mem.regions := by
  unfold Mode.result Reference.request; split <;> (try split) <;> rfl
theorem held (k : Mode) (r : Request) :
    (k.result r).2.held=r.mem.held+(if (k.result r).1 then k.capacity r else 0) := by
  unfold Mode.result
  split
  · unfold Reference.request
    by_cases z : k.capacity r=0
    · simp [z]
    · simp [z]; split <;> rfl
  · rfl
@[simp] theorem Request.size (r : Request) : r.count.toNat=r.len := UInt64.toNat_ofNat_of_lt' r.sized

end Vive.Core.Reference.Library.ByteCopy
