-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Filter.Extract
import Vive.Core.Reference.Library.WordMap.Filter.Position
import Vive.Core.Reference.Library.MapEntry

/-! A replacement changes the value stored in just the selected bucket.
    The following visit starts after it in the rotated order. -/
namespace Vive.Core.Reference.Library.WordMap.Filter.Cursor
variable {K : Type} [KeyForm K] {x : Cursor K}
def edge (x : Cursor K) : MapEntry.Request :=
  ⟨x.t.row x.valid.layout.fits x.read,x.begin_.toUInt64,x.item,x.policy,x.mem,x.pending.length.toUInt64⟩
theorem opens (h : x.start=none) : (MapEntry.spec (.begin_ false) x.edge).out=#[none,some x.token] := by
  have count : x.pending.length=x.t.len := (x.initial h).length_eq
  simp only [MapEntry.spec,edge,MapEntry.wrap,MapEntry.scan,token,state,begin_,h,count,Table.row_len,Table.sameRow]
  simp only [Table.row,mask,UInt64.sub_add_cancel];rfl
theorem closes (x : Cursor K) :
    (MapEntry.spec (.finish false) x.edge).out=#[none,some (x.t.owner x.read)] := by
  simp only [MapEntry.spec,edge,Table.sameOwner]
def offer (x : Cursor K) (v : Value) : MapEntry.Request :=
  let fit := show x.hole.width<UInt64.size by rw [hole,Table.put_width];exact x.valid.layout.fits
  ⟨x.hole.row fit x.read,x.slot.toUInt64,{x.item with value:=v},x.policy,x.mem,x.left⟩
theorem input (x : Cursor K) (v) : (x.offer v).ticket (.scan false)=x.ticket := by
  simp only [offer,MapEntry.Request.ticket,MapEntry.wrap,MapEntry.Request.cursor,Table.sameRow,ticket,state]
  simp only [MapEntry.scan,Table.row,hole,Table.put_width];rfl
theorem slotWord (h : x.live) : x.slot.toUInt64.toNat=x.slot :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (Table.inside (chosen h)) x.valid.layout.fits)
theorem vacantSlot (h : x.live) (v) : (x.offer v).free := by
  have in_ : x.slot<x.hole.width := by rw [hole,Table.put_width];exact Table.inside (chosen h)
  have free : x.hole.at? x.slot=none := Table.put_hit (Table.inside (chosen h))
  simp only [offer,MapEntry.Request.free,Table.row_cells,slotWord h,Table.vacant in_ free]

variable [DecidableEq K]
def keep (x : Cursor K) (h : x.live) (v : Value) : Cursor K :=
  {x with
    read := fun y => if y=x.pair h then v else x.read y
    start := some (x.index+1)
    first := by intro e;cases e
    active := by rintro _ ⟨⟩;exact ⟨Nat.succ_pos _,(bounds h).2⟩}
theorem kept (h : x.live) (v) : x.pending=x.pair h::(x.keep h v).pending := suffix (found h)
theorem unchanged (h : x.live) : (x.keep h x.item.value).read=x.read := by
  funext y
  change (if y=x.pair h then x.item.value else x.read y)=_
  split
  · rename_i same;rw [same,fields h];rfl
  · rfl

private theorem other (h : x.live) (v) (ne : i≠x.slot) :
    (x.t.buckets (x.keep h v).read)[i]?.join=(x.t.buckets x.read)[i]?.join := by
  rw [Table.buckets_at x.t i (x.keep h v).read,Table.buckets_at x.t i x.read]
  cases e:x.t.at? i
  · rfl
  rename_i y
  have diff : y≠x.pair h := by
    intro eq;rw [eq] at e
    exact ne (x.valid.unique _ _ (x.pair h).key (x.pair h).value (x.pair h).value e (chosen h))
  simp [Pair.record,keep,diff]
private theorem rewriteRow (h : x.live) (v) :
    (x.offer v).installed=x.t.storage (x.keep h v).read := by
  have count : x.hole.len+1=x.t.len := Table.erase_len (chosen h)
  simp only [offer,MapEntry.Request.installed,Table.row_len,Table.row_cells,slotWord h,count,Table.storage,hole,Table.put_buckets]
  simp only [Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds]
  congr 1
  apply Array.ext
  · simp
  · intro j _ hj
    have bound : j<(x.t.buckets x.read).size := by simpa using hj
    rw [Array.getElem_setIfInBounds bound]
    by_cases same : x.slot=j
    · subst j
      have old := Table.occupied (read:=(x.keep h v).read) (chosen h)
      rw [getElem?_pos _ x.slot hj] at old
      rw [Option.some.inj old,if_pos rfl,fields h]
      simp [keep,Pair.record,MapScan.Pair.bucket,Pair.fields]
    · have prev := other h v (Ne.symm same)
      rw [getElem?_pos _ j hj,getElem?_pos _ j bound] at prev
      rw [if_neg same];exact prev.symm

theorem restores (h : x.live) (v) :
    let c := MapEntry.spec (.restore (.scan false)) (x.offer v)
    c.ok ∧ c.out=#[none,none,some (x.keep h v).token] := by
  have n : (x.keep h v).pending.length=x.pending.length-1 := by rw [kept h v];rfl
  have pos : (x.offer v).next=(x.keep h v).begin_.toUInt64 := by
    unfold MapEntry.Request.next
    simp only [offer,Table.row,hole,Table.put_width]
    rw [next_op x.valid.layout (Table.inside (chosen h))]
    exact congrArg Nat.toUInt64 (forward h (Nat.le_refl _))
  simp only [MapEntry.spec,vacantSlot h v,if_true,MapEntry.Request.restored,rewriteRow h v,pos,token,n]
  simp only [offer,MapEntry.scan,MapEntry.wrap,Table.row,hole,Table.put_width]
  exact ⟨trivial,rfl⟩
end Vive.Core.Reference.Library.WordMap.Filter.Cursor
