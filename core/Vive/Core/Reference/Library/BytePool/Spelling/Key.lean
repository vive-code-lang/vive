-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Digest.Model
import Vive.Core.Reference.Library.BytePool.Match
import Vive.Core.Reference.Library.WordMap.Model

/-! An ordinal index stores a digest and an ordinal. Its logical key is
    the spelling at that ordinal, independent of arena or query offset. -/
namespace Vive.Core.Reference.Library.BytePool
abbrev Spelling := {xs : Array UInt8 // xs.size<UInt64.size}

namespace Spelling
def bytes (k : Spelling) : ByteView := ⟨.immutable k.val,0,k.val.size⟩
def model (k : Spelling) : PackedKey.Query where
  view := k.bytes
  mem := {}
  policy := {}
  sized := k.property
  backed := by
    refine Or.inr ⟨True.intro,?_,rfl⟩
    change 0+k.val.size ≤ (#[] : Array ByteArray)[ByteRegion.immutable k.val]!.size
    rw [getElem!_pos _ _ (show ByteRegion.valid #[] (.immutable k.val) from True.intro)]
    exact Nat.le_of_eq (Nat.zero_add _)
def raw (k : Spelling) := Digest.hash k.model

instance : WordMap.KeyForm Spelling where
  hash k := WordMap.digest k.raw
  stored k := .byteView k.bytes
  home n k := WordMap.home n k.raw
  empty_fit _ := by simp
  inside k := WordMap.home_lt k.raw

theorem at_ (k : Spelling) (i : Nat) (lt : i<k.val.size) : k.model.data i=k.val[i] := by
  unfold UTF8.Request.data Bytes.byte model bytes
  simp only [Nat.zero_add]
  rw [getElem!_pos _ _ (show ByteRegion.valid #[] (.immutable k.val) from True.intro)]
  change (⟨k.val⟩ : ByteArray)[i]! = _
  rw [getElem!_pos (⟨k.val⟩ : ByteArray) i lt];rfl

def ofQuery (q : PackedKey.Query) : Spelling :=
  ⟨((List.range q.len).map q.data).toArray,by simpa using q.sized⟩

theorem length (q : PackedKey.Query) : (ofQuery q).val.size=q.len := by simp [ofQuery]
theorem content (q : PackedKey.Query) (i : Nat) (lt : i<(ofQuery q).val.size) :
    (ofQuery q).val[i]=q.data i := by simp [ofQuery]

theorem digest (q : PackedKey.Query) : (ofQuery q).raw=Digest.hash q := by
  apply Digest.same
  exact ⟨length q,fun i lt => (at_ _ i lt).trans (content _ i lt)⟩

theorem resident (x : Match.Input) (q : PackedKey.Query) (mem : x.r.mem=q.mem) (v : x.query=q.view)
    (k : Spelling) (stored : x.item.bytes x.r.pool=k.val) :
    x.same ↔ k=ofQuery q := by
  have size : k.val.size=x.item.size.toNat := by rw [←stored,Entry.size_bytes x.inside]
  have data (i : Nat) (lt : i<k.val.size) : k.val[i]=x.r.pool.bytes[x.item.lo+i]! := by
    have seen : i<(x.item.bytes x.r.pool).size := by rw [stored];exact lt
    have ok : x.item.lo+i<x.r.pool.bytes.size := by
      have in_ := x.inside
      unfold Entry.within Entry.hi at in_
      omega
    rw [getElem!_pos x.r.pool.bytes _ ok]
    simpa [stored] using (show (x.item.bytes x.r.pool)[i]=x.r.pool.bytes[x.item.lo+i] from Array.getElem_extract seen)
  rw [Match.Input.same_iff,mem,v]
  change (x.item.size.toNat=q.len ∧ ∀ i<q.len,x.r.pool.bytes[x.item.lo+i]! = q.data i) ↔ _
  constructor
  · rintro ⟨len,eq⟩
    apply Subtype.ext
    refine Array.ext (by rw [length,size,len]) ?_
    intro i lt inside
    rw [data i lt,content q i inside]
    exact eq i (by omega)
  · rintro rfl
    refine ⟨size.symm.trans (length q),fun i lt => ?_⟩
    have seen : i<(ofQuery q).val.size := by rw [length];exact lt
    rw [←data i seen,content q i seen]

end Spelling
end Vive.Core.Reference.Library.BytePool
