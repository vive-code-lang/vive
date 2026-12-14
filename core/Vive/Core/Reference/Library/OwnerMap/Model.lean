-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerKey.Equal
import Vive.Core.Reference.Library.MapProbe.Search
import Vive.Core.Reference.Library.MapScan.Model
import Vive.Core.Reference.Library.WordMap.Model

/-! Owner maps compare the words in each key. Equal keys can have
    different allocation identities, and distinct keys can have equal
    digests. A lookup returns the original resident. -/
namespace Vive.Core.Reference.Library.OwnerMap
open OwnerKey (Key)
open WordMap (Layout mask room)

def home (n : Nat) (k : Key) := (k.hash &&& mask n).toNat
theorem home_fit (n : Nat) (k : Key) : home n k<2^64 := UInt64.toNat_lt_size _
theorem home_lt (k : Key) (nz : 0<n) : home n k<n := by
  by_cases fit : n<2^64
  · exact Digest.bucket_lt _ fit nz
  · exact Nat.lt_of_lt_of_le (home_fit n k) (Nat.le_of_not_gt fit)

instance : WordMap.KeyForm Key := ⟨Key.hash,Key.owner,home,home_lt⟩

abbrev Pair := WordMap.Pair Key
abbrev Table := WordMap.Table Key
def wordValue := WordMap.wordValue (K:=Key)
def Pair.fields (read : Pair → Value) (x : Pair) : MapScan.Pair := ⟨x.key.hash,x.key.owner,read x⟩

namespace Table
variable {t : Table}

/-- The map probes by contents. The structural equality of full keys
    also distinguishes allocation identities in the physical table. -/
def search (t : Table) (k : Key) : MapProbe.Search Pair := ⟨t.cells,home t.width k,(·.key.same k)⟩
theorem physical (i : Nat) (read : Pair → Value) :
    (t.buckets read)[i]?.join = ((t.at? i).map (Pair.fields read)).map MapScan.Pair.bucket := by
  rw [WordMap.Table.buckets_at t i read];cases t.at? i <;> rfl

structure Valid (t : Table) : Prop where
  layout : Layout t.width
  load : t.len ≤ room t.width
  unique : ∀ i j x y, t.at? i=some x → t.at? j=some y → x.key.same y.key → i=j
  reachable : ∀ i x, t.at? i=some x → ∀ j<t.width, (t.search x.key).dist j<(t.search x.key).dist i → t.at? j≠none

theorem Valid.search (v : t.Valid) (k : Key) : (t.search k).Valid := by
  refine ⟨home_lt k,fun nz => Nat.lt_of_le_of_lt v.load (v.layout.spare nz),?_,?_⟩
  · intro i j x y h g yes other
    exact v.unique i j x y h g (Key.same_of_match yes other)
  · intro i x hit yes j inside near
    have eq : x.key.hash=k.hash := Key.same_hash yes
    apply v.reachable i x hit j inside
    simpa [MapProbe.Search.dist,Table.search,home,eq] using near

/-- Count the earlier buckets requiring structural comparison. -/
def collisions (t : Table) (k : Key) : Nat → Nat
  | 0 => 0
  | d+1 =>
    let extra := match t.at? ((t.search k).pos d) with
      | none => 0
      | some y => if y.key.hash=k.hash then 1 else 0
    t.collisions k d + extra

def work (t : Table) (k : Key) :=
  let d := (t.search k).depth
  k.cells.size + d + (1+k.cells.size)*t.collisions k d

end Table
end Vive.Core.Reference.Library.OwnerMap
