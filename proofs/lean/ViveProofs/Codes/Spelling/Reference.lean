-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Spelling
import ViveProofs.Codes.Lookup.Memory

/-! Scalar reads from Reference views of the generated literals. -/
namespace ViveProofs.Codes
open Vive.Core Reference
open Lookup (contents segment word natural)

private theorem reverse_value (bytes : List UInt8) (short : bytes.length ≤ 8) :
    (word bytes.reverse).toNat = bytes.foldr (fun b n => b.toNat + 256*n) 0 := by
  rw [Lookup.word_eq (by simpa using short),natural,List.foldl_reverse]
  congr 1
  funext b n
  omega

private theorem value_at (m : Memory) (v : ByteView) (layout : ByteLayout)
    (le_ : !layout.bigEndian) (bound_ : (i+1)*layout.bytes ≤ v.length) :
    (v.wordAt m (i*layout.bytes) layout).toNat = packedWord (contents m v).toArray layout.bytes i := by
  have fit : i*layout.bytes + layout.bytes ≤ v.length := by simpa [Nat.add_mul] using bound_
  have narrow : layout.bytes ≤ 8 := by cases layout <;> decide
  let part := ((contents m v).drop (i*layout.bytes)).take layout.bytes
  have small : part.length ≤ 8 := by simp only [part,List.length_take]; omega
  rw [Lookup.word_load,if_neg (by simpa using le_),←Lookup.read_segment fit]
  exact reverse_value part small

/-- Reference views holding the decoded literals recover the endpoints
    and the exact cell within the payload. -/
theorem ByteWindow.reference {pool : Vive.Surface.Frame.BytePool} (window : ByteWindow pool i bytes)
    (m : Memory) (ends text : ByteView)
    (offsets : ByteLiterals.decode pool.offsets = .ok (contents m ends).toArray)
    (payload : ByteLiterals.decode pool.payload = .ok (contents m text).toArray) :
    let w := pool.layout.bytes
    let lo := (ends.wordAt m (i*w) pool.layout).toNat
    let hi := (ends.wordAt m ((i+1)*w) pool.layout).toNat
    (i+2)*w ≤ ends.length ∧ lo ≤ hi ∧ hi ≤ text.length ∧
      segment m text lo (hi-lo) = bytes := by
  obtain ⟨_,_,oe,pe,le_,fits,ordered,last,match_⟩ := window
  rw [offsets] at oe
  rw [payload] at pe
  cases Except.ok.inj oe
  cases Except.ok.inj pe
  simp only [List.size_toArray,Lookup.contents_length] at fits last
  have first : (i+1)*pool.layout.bytes ≤ ends.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) fits
  dsimp only
  rw [value_at m ends _ le_ first, value_at m ends _ (i:=i+1) le_ fits]
  refine ⟨fits,ordered,last,?_⟩
  rw [←Lookup.read_segment (by omega)]
  exact match_

/-- A Reference view of the sparse key literal supplies the value
    assigned to that row. -/
theorem Group.sparse_read (model : Group g tokens) (m : Memory) (v : ByteView)
    (index : g.spellings.1 = .sorted keys)
    (data : ByteLiterals.decode keys = .ok (contents m v).toArray)
    (hit : (Vive.Surface.Frame.NameIndex.arrange g.members).1[i]? = some item) :
    let layout := g.spellings.2.layout
    (i+1)*layout.bytes ≤ v.length ∧ (v.wordAt m (i*layout.bytes) layout).toNat = item.2 := by
  let layout := g.spellings.2.layout
  let rows := (Vive.Surface.Frame.NameIndex.arrange g.members).1
  obtain ⟨source,order,table,limit,top,fmt⟩ := model.sparse_keys index
  rw [table] at data
  change rows[i]? = some item at hit
  have key : (rows.map Prod.snd)[i]? = some item.2 := by simp [hit]
  obtain ⟨at_,entry⟩ := Array.getElem?_eq_some_iff.mp hit
  have live := source.mem_iff.mp (Array.mem_toList.mpr (Array.mem_of_getElem entry))
  have fits := (model.index.legal.bounds item live).2
  have stored := packed_length data
  simp only [List.size_toArray,Lookup.contents_length,Array.size_map] at stored
  have last : rows.size-1 < rows.size := by omega
  have bounded : item.2 ≤ rows.back!.2 := by
    rw [←entry,Array.back!,getElem!_pos rows _ last]
    by_cases final : i = rows.size-1
    · simp [final]
    · have lt := List.pairwise_iff_getElem.mp order i (rows.size-1) (by simpa using at_) (by simpa using last) (by omega)
      exact Nat.le_of_lt lt
  obtain ⟨little,enough⟩ := index_layout fits (Nat.le_trans bounded top)
  rw [←fmt] at little enough
  have inView : (i+1)*layout.bytes ≤ v.length := by rw [stored]; exact Nat.mul_le_mul_right _ at_
  exact ⟨inView,(value_at m v layout little inView).trans (packed_at key fits enough data).2⟩

end ViveProofs.Codes
