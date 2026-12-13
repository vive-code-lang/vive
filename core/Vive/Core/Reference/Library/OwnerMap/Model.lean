-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerKey.Equal
import Vive.Core.Reference.Library.MapProbe.Search
import Vive.Core.Reference.Library.MapScan.Model
import Vive.Core.Reference.Library.WordMap.Placement

/-! Owner maps compare the words in each key. Equal keys can have
    different allocation identities, and distinct keys can have equal
    digests. A lookup returns the original resident. -/
namespace Vive.Core.Reference.Library.OwnerMap
open OwnerKey (Key)
open WordMap (Layout mask room)

def home (n : Nat) (k : Key) := (k.hash &&& mask n).toNat
theorem home_fit (n : Nat) (k : Key) : home n k<2^64 := UInt64.toNat_lt_size _
theorem home_lt (layout : Layout n) (k : Key) (nz : 0<n) : home n k<n := by
  have dec : mask n=(n-1).toUInt64 := (UInt64.ofNat_sub nz).symm
  have fit := layout.fits
  rw [home,dec,UInt64.toNat_and,UInt64.toNat_ofNat_of_lt' (show n-1<2^64 by omega)]
  exact Nat.lt_of_le_of_lt (Nat.and_le_right ..) (by omega)

structure Pair where
  key : Key
  value : UInt64

def wordValue (x : Pair) := Value.word x.value
def Pair.fields (read : Pair → Value) (x : Pair) : MapScan.Pair := ⟨x.key.hash,x.key.owner,read x⟩

structure Table where
  cells : Array (Option Pair)

namespace Table
variable {t : Table}

def width (t : Table) := t.cells.size
def len (t : Table) := (t.cells.toList.filterMap id).length
def at? (t : Table) (i : Nat) := t.cells[i]?.join
def search (t : Table) (k : Key) : MapProbe.Search Pair := ⟨t.cells,home t.width k,(·.key.same k)⟩
def buckets (t : Table) (read : Pair → Value) := t.cells.map (Option.map fun x => (x.fields read).bucket)
def storage (t : Table) (read : Pair → Value) := Value.indexed t.len (t.buckets read)
def owner (t : Table) (read : Pair → Value) := Value.record [t.storage read,.word (mask t.width)]

theorem physical (i : Nat) (read : Pair → Value) :
    (t.buckets read)[i]?.join = ((t.at? i).map (Pair.fields read)).map MapScan.Pair.bucket := by
  rw [buckets,Array.getElem?_map,at?]
  cases t.cells[i]? with
  | none => rfl
  | some x => cases x <;> rfl

structure Valid (t : Table) : Prop where
  layout : Layout t.width
  load : t.len ≤ room t.width
  unique : ∀ i j x y, t.at? i=some x → t.at? j=some y → x.key.same y.key → i=j
  reachable : ∀ i x, t.at? i=some x → ∀ j<t.width, (t.search x.key).dist j<(t.search x.key).dist i → t.at? j≠none

theorem Valid.search (v : t.Valid) (k : Key) : (t.search k).Valid := by
  refine ⟨home_lt v.layout k,fun nz => Nat.lt_of_le_of_lt v.load (v.layout.spare nz),?_,?_⟩
  · intro i j x y h g yes other
    have e : x.key.cells.toList=k.cells.toList := of_decide_eq_true yes
    have f : y.key.cells.toList=k.cells.toList := of_decide_eq_true other
    exact v.unique i j x y h g (decide_eq_true (e.trans f.symm))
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
