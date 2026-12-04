-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Surface.Frame.CodeLookup

def source : String := include_str "std/code_lookup.vive"

namespace Packing

abbrev Item := Array UInt8 × Nat

def count (n : Nat) := if n < 2 then 1 else 2 ^ ((n-1).log2 + 1)

/-- The worker reads the first, middle and last byte and masks the
    same weighted sum by the power-of-two bucket count minus one. -/
def index (mask : Nat) (xs : Array UInt8) :=
  let n := xs.size
  let first : UInt8 := xs[0]!
  let middle : UInt8 := xs[n/2]!
  let last : UInt8 := xs[n-1]!
  let key := n.toUInt64 * 257 + first.toUInt64 * 131 + middle.toUInt64 * 17 + last.toUInt64
  (key &&& mask.toUInt64).toNat

/-- The final word ends exactly at the end of the name, overlapping
    the preceding word when the length is not a multiple of eight. -/
def block (xs : Array UInt8) (k : Nat) :=
  let start := min (8*k) (xs.size-8)
  xs.foldl (fun (w : UInt64) b => (w <<< 8) ||| b.toUInt64) 0 start (min (start+8) xs.size)

structure Entry where
  size : Nat
  words : List UInt64
  tag : Nat
  deriving DecidableEq

def entry (item : Item) : Entry :=
  let n := item.1.size
  ⟨n,(List.range ((n+7)/8)).map (block item.1),item.2⟩

/-- Within a bucket, compare the length and the big-endian words in
    the order used by the search procedure. -/
def Entry.key (e : Entry) := (e.size,e.words)

def before (a b : Entry) := (compare a.key b.key).isLE

def place (mask : Nat) (bs : Array (List Entry)) (item : Item) :=
  bs.modify (index mask item.1) (entry item :: ·)

def buckets (names : Array Item) :=
  let n := count names.size
  let bs := names.foldl (place (n-1)) (Array.replicate n [])
  bs.map (List.mergeSort · before)

structure Image where
  longest : Nat := 0
  largest : Nat := 0
  words : Array UInt64 := #[]
  offsets : Array Nat := #[0]
  tags : Array Nat := #[]
  boundaries : Array Nat := #[0]

def byteEnd (prev : Nat) (e : Entry) := 8*((prev+7)/8) + e.size

@[specialize] def positions (next : Nat → α → Nat) (items : List α) :=
  items.foldl (fun (out : Array Nat) x => out.push (next out.back! x)) #[0]

def collect (groups : List (List Entry)) : Image :=
  let items := groups.flatten
  { words := (items.flatMap Entry.words).toArray
    tags := (items.map Entry.tag).toArray
    offsets := positions byteEnd items
    boundaries := positions (fun pos xs => pos+xs.length) groups
    longest := items.foldl (fun n x => max n x.size) 0
    largest := items.foldl (fun n x => max n x.tag) 0 }

def generate (items : Array Item) := collect (buckets items).toList

def width (bound : Nat) : String :=
  if bound < 256 then "u8" else if bound < 65536 then "u16" else if bound < 2^32 then "u32" else "u64"

def table (group suffix : String) (values : List Nat) (bound : Nat) :=
  #[s!"private table {group}_{suffix} {width bound}", "  " ++ String.intercalate " " (values.map toString), "end"]

def Image.render (t : Image) (group : String) :=
  table group "names" (t.words.toList.map UInt64.toNat) (2^(8 * min 8 t.longest) - 1) ++
  table group "offsets" t.offsets.toList (8*t.words.size) ++
  table group "tags" t.tags.toList t.largest ++
  table group "buckets" t.boundaries.toList t.tags.size

end Packing

def tables (group : String) (names : Array (Array UInt8 × Nat)) : Array String × Nat × Nat :=
  let t := Packing.generate names
  (t.render group,t.longest,Packing.count names.size-1)

end Vive.Surface.Frame.CodeLookup
