-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Pool
import ViveProofs.Codes.Window
import ViveProofs.Codes.Spelling.Rows
import ViveProofs.CodeColumns.Index
import ViveProofs.CoreSyntax.Layouts.Order

/-! A byte column has the same cell contents in a source or archive.
    Literal reads and two indexed endpoint loads recover those bytes. -/
namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open CodeColumns (Column byteValue byteToken)
open Vive.Source (Line)
open CoreSyntax.Layouts (Matches)
open Codes (ByteWindow)
open Text.Hex (encode)

def ByteCell (a : CodeGroup.Attributes) (j : Nat) (row : Line) (data : List UInt8) :=
  ∃ raw, row.words[j+1]? = some raw ∧
    match a with
    | .compiled _ => raw = encode data
    | .source .. => Grammar.ByteCells.Literal raw data

theorem ByteCell.read (h : ByteCell a j row data) (bytes : col.encoding = .bytes) :
    byteValue a col j row = .ok (encode data) := by
  obtain ⟨raw,at_,payload⟩ := h
  simp only [byteValue,at_]
  cases a with
  | compiled _ => cases payload; rfl
  | source _ _ =>
    cases col
    cases bytes
    exact (bytes_iff ..).mpr ⟨data,payload,rfl⟩

private def width (hex : String) := hex.utf8ByteSize/2

private theorem length (xs : List (List UInt8)) :
    width (String.join (xs.map encode)) = (xs.flatMap id).length := by
  simp [width,Text.Hex.joined,Text.Hex.encoded_size]

private theorem contents {a j col rows parts} (cells : Matches (ByteCell a j) rows parts)
    (bytes : col.encoding = .bytes) (acc) :
    (rows.foldlM (fun buf row => do return BytePool.append width buf (←byteValue a col j row)) acc) =
      .ok ((parts.map encode).foldl (BytePool.append width) acc) := by
  induction cells generalizing acc with
  | nil => rfl
  | cons h _ ih => rw [List.foldlM_cons,h.read bytes]; exact ih _

def ByteRows (a : CodeGroup.Attributes) (j : Nat) (parts : List (List UInt8)) :=
  Matches (ByteCell a j) (a.declaration.body.toList.drop 1) parts

/-- A literal index selects the same bytes without constructing the pool. -/
theorem ByteRows.literal (cells : ByteRows a j parts) (bytes : col.encoding = .bytes)
    (index : n.toNat? = some i) (hit : parts[i]? = some data) :
    (ByteColumn.read a col j).literal? n = some (byteToken (encode data),data.length) ∧
      Vive.Core.ByteLiterals.decode (byteToken (encode data)) = .ok data.toArray := by
  obtain ⟨row,at_,h⟩ := Matches.index cells hit
  have selected : a.declaration.body[i+1]? = some row := by
    simpa [List.getElem?_drop,Nat.add_comm] using at_
  exact ⟨by simp [ByteColumn.read,index,selected,h.read bytes,Except.toOption,Text.Hex.encoded_size],byte_token _⟩

def packed (parts : List (List UInt8)) : BytePool :=
  let buf := ByteWindow.collect width (parts.map encode)
  let fmt := BytePool.layoutFor buf.2.back!
  ⟨parts.length,fmt,BytePool.words buf.2 fmt.bytes,byteToken buf.1⟩

theorem ByteRows.pool (cells : ByteRows a j parts) (bytes : col.encoding = .bytes) :
    (ByteColumn.read a col j).pool.get = .ok (packed parts) := by
  let rows := a.declaration.body
  have count : rows.size-1 = parts.length := by simpa [rows] using Matches.length cells
  have tail : (rows.extract 1 rows.size).toList = rows.toList.drop 1 := by
    rw [Array.toList_extract,List.extract]
    apply List.take_of_length_le; simp
  change BytePool.column rows (byteValue a col j) = _
  unfold BytePool.column
  have made := contents cells bytes ("",#[0])
  unfold width at made
  rw [Array.foldlM_start_stop,←Array.foldlM_toList,tail,count]
  dsimp only [rows]
  rw [made]; rfl

/-- A pair of consecutive endpoints bounds the exact bytes of each cell. -/
theorem window (fits : parts.flatten.length < 2^64) (hit : parts[i]? = some data) :
    ByteWindow (packed parts) i data := by
  let buf := ByteWindow.collect width (parts.map encode)
  let fmt := BytePool.layoutFor buf.2.back!
  have h : ByteWindow.Offsets width (parts.map encode) buf := ByteWindow.offsets rfl _
  have decoded : Vive.Core.ByteLiterals.decode (byteToken buf.1) = .ok (parts.flatMap id).toArray := by
    rw [h.text,joined_bytes]; simp
  have enough : width buf.1 < 2^64 := by rw [h.text,length]; simpa using fits
  have load : !fmt.bigEndian ∧ width buf.1 < 2^(8*fmt.bytes) := by
    unfold fmt
    rw [h.top]
    exact Codes.index_layout enough (Nat.le_refl _)
  exact ByteWindow.of_offsets h length decoded enough fmt load hit

private theorem pair (h : Valid codes fields r) (live : j < fields.size)
    (bytes : fields[j]!.encoding = .bytes) (src doc names) :
    ∃ data, ByteCell (.source src names) j r.source data ∧ ByteCell (.compiled doc) j r.header data := by
  have meaning := h.cell live
  simp only [Meaning,bytes] at meaning
  obtain ⟨data,lit,encoded⟩ := meaning
  refine ⟨data,⟨_,?_,lit⟩,⟨_,?_,encoded⟩⟩
  · have ok : j < r.source.words.tail.length := by rw [h.2.1]; exact live
    rw [←List.getElem?_tail,getElem?_pos r.source.words.tail j ok,getElem!_pos r.source.words.tail j ok]
  · have ok : j < r.values.length := by rw [h.size]; exact live
    change (memberName r.source :: r.values)[j+1]? = some _
    simp [getElem?_pos r.values j ok,getElem!_pos r.values j ok]

/-- Each admitted source cell and its exported header cell describe
    the same bytes. Both readers therefore construct the same pool. -/
theorem exported_column (schema : Schema d layout) (read : CodeColumns.columns d locate = .ok fields)
    (emitted : CodeColumns.elaborate codes d locate = .ok out) (live : j < fields.size)
    (bytes : fields[j]!.encoding = .bytes) (names) :
    ∃ doc parts, out[0]? = some doc ∧
      ByteRows (.source (.pure d) names) j parts ∧ ByteRows (.compiled doc) j parts := by
  obtain ⟨rows,valid,done⟩ := materialized schema read emitted
  let doc := {d with body := (d.body[0]! :: rows.map Material.header).toArray}
  have both (ms : List Material) (good : ∀ r ∈ ms, Valid codes fields r) :
      ∃ parts, Matches (ByteCell (.source (.pure d) names) j) (ms.map Material.source) parts ∧
        Matches (ByteCell (.compiled doc) j) (ms.map Material.header) parts := by
    induction ms with
    | nil => exact ⟨[],.nil,.nil⟩
    | cons r tail ih =>
      obtain ⟨p,src,arch⟩ := pair (good r (by simp)) live bytes (.pure d) doc names
      obtain ⟨parts,a,b⟩ := ih (fun r hr => good r (.tail _ hr))
      exact ⟨p::parts,.cons src a,.cons arch b⟩
  obtain ⟨parts,src,arch⟩ := both rows valid.2
  refine ⟨doc,parts,?_,?_,arch⟩
  · rw [←Array.getElem?_toList,done]; rfl
  · rw [valid.1] at src
    exact src

end ViveProofs.CodeColumns
