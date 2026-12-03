-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Payload

/-! Collection models quantify over resident values of any element type.
    Sparse storage counts precisely the occupied slots. Dense descriptors
    remember their underlying array and their absolute endpoints. -/
namespace Vive.Core.Reference.Library.Collection

inductive Form where | buffer | sparse | slice | compact
  deriving DecidableEq

abbrev Store : Form → Type
  | .buffer => Nat × Array Value
  | .sparse => Array (Option Value)
  | .slice => Subarray Value
  | .compact => Nat × Compaction Value

namespace Store
def blank : (f : Form) → Store f
  | .buffer => (0,#[]) | .sparse => #[] | .slice => #[].toSubarray | .compact => (0,.startAt #[] 0)
def count (rows : Array (Option Value)) := (rows.toList.filterMap id).length
def len : {f : Form} → Store f → Nat
  | .buffer,b => b.2.size | .sparse,b => count b | .slice,b => b.size | .compact,b => b.2.pending.size
def cap : {f : Form} → Store f → Nat
  | .buffer,b => b.1 | .sparse,b => b.size | .slice,b => b.size | .compact,b => b.1
def slice (s : Subarray Value) := Value.slice s.array s.start s.stop
def raw : {f : Form} → Store f → Value
  | .buffer,b => .buffer b.1 b.2 | .sparse,b => .indexed (count b) b
  | .slice,b => slice b | .compact,b => .compact b.1 b.2
def range : {f : Form} → Store f → Subarray Value
  | .buffer,b => b.2.toSubarray | .slice,b => b | .compact,b => b.2.pending.toArray.toSubarray
  | .sparse,_ => #[].toSubarray
def get : {f : Form} → Store f → Nat → Option Value
  | .sparse,rows,i => (rows[i]?).join
  | _,s,i => (range s)[i]?
def inside {f : Form} (s : Store f) (i n : Nat) := decide (i+n ≤ (range s).size)
def part {f : Form} (s : Store f) (i n : Nat) :=
  let v := range s
  Value.slice v.array (v.start+i) (v.start+i+n)

theorem length {f : Form} (s : Store f) (dense : f ≠ .sparse) : (range s).size = len s := by
  cases f <;> try contradiction
  all_goals simp [range,len,Array.toSubarray,Subarray.size,Compaction.pending_size,Compaction.pending_toArray]

theorem unpack (s : Subarray Value) : s.array.toSubarray s.start s.stop = s := by
  cases s with
  | mk a lo hi h e => simp [Array.toSubarray,h,e]
theorem denseGet (a : Array Value) (i : Nat) : (a.toSubarray)[i]?=a[i]? := by
  simp [Array.toSubarray,Subarray.size,getElem?_def]
  split
  · rename_i h
    change some (a[0+i]'(by omega)) = some a[i]
    simp
  · rfl
end Store

structure Source where
  kind : Form
  name : String
  deriving DecidableEq

structure Input where
  store : (s : Source) → Store s.kind := fun s => Store.blank s.kind
  scalar : String → UInt64 := fun _ => 0
  object : String → Value := fun _ => .word 0
  policy : RunPolicy := {}
  mem : Memory := {}

def Input.bind (r : Input) (s : Source) (data : Store s.kind) : Input :=
  {r with store := fun target => if h : s=target then h ▸ data else r.store target}

@[simp] theorem Input.bound (r : Input) (s : Source) (data : Store s.kind) : (r.bind s data).store s=data := by
  simp [bind]

def Source.len (s : Source) (r : Input) := Store.len (r.store s)
def Source.cap (s : Source) (r : Input) := Store.cap (r.store s)
def Source.get (s : Source) (r : Input) := Store.get (r.store s)
def Source.view (s : Source) (r : Input) := Store.range (r.store s)
def Source.encode (s : Source) (r : Input) := Store.raw (r.store s)

end Vive.Core.Reference.Library.Collection
