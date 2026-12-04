-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Octets.Data

/-! Collection models quantify over resident values of any element type.
    Sparse storage counts precisely the occupied slots. Dense descriptors
    remember their underlying array and their absolute endpoints. -/
namespace Vive.Core.Reference.Library.Collection

inductive Form where | buffer | sparse | slice | compact | owner | span | bytes | octetBuffer | octetSlice
  deriving DecidableEq

def Form.erased : Form → Form | .octetBuffer => .buffer | .octetSlice => .slice | f => f
def Form.octets : Form → Bool | .octetBuffer | .octetSlice => true | _ => false

abbrev Store : Form → Type
  | .buffer => Nat × Array Value
  | .sparse => Array (Option Value)
  | .slice => Subarray Value
  | .compact => Nat × Compaction Value
  | .owner => Nat × Array UInt64
  | .span => Subarray UInt64
  | .bytes => ByteView
  | .octetBuffer => Nat × Octets.Buffer
  | .octetSlice => Octets.View

namespace Store
def blank : (f : Form) → Store f
  | .buffer => (0,#[]) | .sparse => #[] | .slice => #[].toSubarray | .compact => (0,.startAt #[] 0)
  | .owner => (0,#[]) | .span => #[].toSubarray | .bytes => default
  | .octetBuffer => (0,⟨#[],Octets.blank⟩) | .octetSlice => ⟨_,Octets.blank⟩
def count (rows : Array (Option Value)) := (rows.toList.filterMap id).length
def len : {f : Form} → Store f → Nat
  | .buffer,b => b.2.size | .sparse,b => count b | .slice,b => b.size | .compact,b => b.2.pending.size
  | .owner,b => b.2.size | .span,b => b.size | .bytes,b => b.length
  | .octetBuffer,b => b.2.val.size | .octetSlice,b => b.val.size
def cap : {f : Form} → Store f → Nat
  | .buffer,b => b.1 | .sparse,b => b.size | .slice,b => b.size | .compact,b => b.1
  | .owner,b => b.2.size | .span,b => b.size | .bytes,b => b.length
  | .octetBuffer,b => b.1 | .octetSlice,b => b.val.size
def slice (s : Subarray Value) := Value.slice s.array s.start s.stop
def raw : {f : Form} → Store f → Value
  | .buffer,b => .buffer b.1 b.2 | .sparse,b => .indexed (count b) b
  | .slice,b => slice b | .compact,b => .compact b.1 b.2
  | .owner,b => .owner b.1 b.2 | .span,b => .span b | .bytes,b => .byteView b
  | .octetBuffer,b => .buffer b.1 b.2.val | .octetSlice,b => slice b.val
def range : {f : Form} → Store f → Subarray Value
  | .buffer,b => b.2.toSubarray | .slice,b => b | .compact,b => b.2.pending.toArray.toSubarray
  | .octetBuffer,b => b.2.val.toSubarray | .octetSlice,b => b.val
  | _,_ => #[].toSubarray
def get : {f : Form} → Store f → Nat → Option Value
  | .sparse,rows,i => (rows[i]?).join
  | _,s,i => (range s)[i]?
def inside {f : Form} (s : Store f) (i n : Nat) := decide (i+n ≤ (range s).size)
def part {f : Form} (s : Store f) (i n : Nat) :=
  let v := range s
  Value.slice v.array (v.start+i) (v.start+i+n)

def dense : Form → Bool | .buffer | .slice | .compact | .octetBuffer | .octetSlice => true | _ => false

theorem initialized {d : Store k} (h : k.octets) : Octets.Valid (range d) := by
  cases k <;> try contradiction
  · exact d.2.property
  · exact d.property
def words : {f : Form} → Store f → Subarray UInt64
  | .owner,b => b.2.toSubarray | .span,b => b | _,_ => #[].toSubarray
def bytes : {f : Form} → Store f → ByteView | .bytes,b => b | _,_ => default
def wordPart {f : Form} (s : Store f) (i n : Nat) := Value.span ((Span.project (words s) i n).getD #[].toSubarray)
def bytePart {f : Form} (s : Store f) (i n : Nat) := Value.byteView (((bytes s).window i n).getD default)
theorem length {f : Form} (s : Store f) (dense : dense f) : (range s).size = len s := by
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
