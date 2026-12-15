-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Classes.Ord
import Std.Data.HashMap.Basic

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

/-- Read a big-endian word in place. The native fold needs an in-bounds stop. -/
@[inline] def load (xs : Array UInt8) (start width : Nat) :=
  xs.foldl (fun (w : UInt64) b => (w <<< 8) ||| b.toUInt64) 0 start (min (start+width) xs.size)

/-- The final word ends exactly at the end of the name, overlapping
    the preceding word when the length is not a multiple of eight. -/
def block (xs : Array UInt8) (k : Nat) :=
  load xs (min (8*k) (xs.size-8)) 8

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
  { words := items.foldl (fun words e => e.words.foldl Array.push words) #[]
    tags := (items.map Entry.tag).toArray
    offsets := positions byteEnd items
    boundaries := positions (fun pos xs => pos+xs.length) groups
    longest := items.foldl (fun n x => max n x.size) 0
    largest := items.foldl (fun n x => max n x.tag) 0 }

def generate (items : Array Item) := collect (buckets items).toList

def cellBytes (bound : Nat) :=
  if bound < 256 then 1 else if bound < 65536 then 2 else if bound < 2^32 then 4 else 8

def width (bound : Nat) : String :=
  match cellBytes bound with
  | 1 => "u8"
  | 2 => "u16"
  | 4 => "u32"
  | _ => "u64"

@[specialize] def table [ToString α] (group suffix : String) (values : Array α) (bound : Nat) :=
  let text := if values.isEmpty then "  " else
    values.foldl (fun out n => out.push ' ' ++ toString n) " "
  #[s!"table {group}_{suffix} {width bound}", text]

def Image.render (t : Image) (group : String) :=
  table group "names" t.words (2^(8 * min 8 t.longest) - 1) ++
  table group "offsets" t.offsets (8*t.words.size) ++
  table group "tags" t.tags t.largest ++
  table group "buckets" t.boundaries t.tags.size

end Packing

def tables (group : String) (names : Array (Array UInt8 × Nat)) : Array String × Nat × Nat :=
  let t := Packing.generate names
  (t.render group,t.longest,Packing.count names.size-1)

namespace Literals

/-- Each read covers a complete machine scalar. The last one reaches
    the spelling's final byte, overlapping the previous read if needed. -/
def width (n : Nat) := if n < 2 then 1 else if n < 4 then 2 else if n < 8 then 4 else 8

def count (n : Nat) := (n + width n - 1) / width n

def positions (n : Nat) := (List.range (count n)).map fun i => min (i * width n) (n - width n)

def value (key : Array UInt8) (pos : Nat) :=
  Packing.load key pos (width key.size)

def longest (keys : Array Packing.Item) :=
  keys.foldl (fun n (key,_) => max n key.size) 0

/-- A bucket probe reads up to three distinct hash bytes and two endpoints.
    A first hit also reads two offsets, one stored word and a tag. Charge
    the literal chain for each length and the busiest group's word tests. -/
def prefer (keys : Array Packing.Item) : Bool := Id.run do
  let fits := fun (bytes lengths depth : Nat) =>
    let bucket := bytes + 2
    lengths < bucket && lengths + depth < bucket + 4
  let mut groups : Std.HashMap Nat Nat := {}
  let mut depth := 0
  for (key,_) in keys do
    let n := key.size
    let sum := groups.getD n 0 + count n
    groups := groups.insert n sum
    depth := max depth sum
    unless fits 3 groups.size depth do return false
  return fits (min 3 (longest keys)) groups.size depth

def rows (operation : String) (keys : Array Packing.Item) : Array String := Id.run do
  let mut body := #[s!"fn {operation} name:bytes -> tag:word", "  let n chunk:word", "  bytes.len n name",
    "  lt 0 n else missing", s!"  le n {longest keys} else missing"]
  for i in [:keys.size] do
    let (key,tag) := keys[i]!
    let next := s!"next{i}"
    let layout := if width key.size == 1 then "u8" else s!"u{8*width key.size}be"
    body := body.push s!"  eq n {key.size} else {next}"
    for pos in positions key.size do
      body := body.push s!"  bytes.read chunk name {pos} {layout} else {next}"
      body := body.push s!"  eq chunk {value key pos} else {next}"
    body := (body.push s!"  return {tag}").push s!"  {next}:"
  return (body.push "  missing:").push "  fail"

end Literals

end Vive.Surface.Frame.CodeLookup
