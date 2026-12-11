-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Index

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

open Vive.Source (Declaration Line)

private def exported (d : Declaration) (rows : List Material) :=
  {d with body := (d.body[0]! :: rows.map Material.header).toArray}

private theorem exported_schema (h : Schema d fields) (rows : List Material) : Schema (exported d rows) fields := by
  obtain ⟨head,first,idx,names,present⟩ := h
  refine ⟨head,first,?_,names,present⟩
  simp [exported]
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp idx
  rw [getElem!_pos d.body 0 bound,eq]

private theorem exported_names (h : Schema d fields) (rows : List Material) :
    Codes.names (vocabulary (exported d rows)).body = (rows.map Material.source).map memberName := by
  rw [vocabulary_names (exported_schema h rows)]
  change ((rows.map Material.header).flatMap (fun row => row.words.take 1)) = _
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons,List.flatMap_cons,ih]
    rfl

/-- Rebuilding the name index from the exported attribute header recovers the
    complete ordered declaration and every tag, including for a declaration
    whose source spells its dense tags explicitly. -/
theorem archive_roundtrip (h : Schema d layout)
    (read : CodeGroup.read (vocabulary d).header (vocabulary d).body = .ok g)
    (approved : header g d locate = .ok d) (emitted : elaborate codes d locate = .ok decls) :
    ∃ doc loaded, decls[0]? = some doc ∧ Schema doc layout ∧
      CodeGroup.read (vocabulary doc).header (vocabulary doc).body = .ok loaded ∧
      loaded.members = g.members ∧ ∀ (key : String), loaded.byName[key]? = g.byName[key]? := by
  obtain ⟨_,parsed,_⟩ := bind_ok emitted
  obtain ⟨rows,valid,eq⟩ := materialized h parsed emitted
  let doc := exported d rows
  have names : Codes.names (vocabulary doc).body = g.members.toList.map Prod.fst := by
    rw [exported_names h,valid.1,keys_eq h read emitted]
  have numbered := dense_numbering (Codes.read_sound read) ((header_iff g h).mp approved).2
  rw [← names] at numbered
  obtain ⟨loaded,pass,same⟩ := (Codes.read_iff (header := (vocabulary doc).header)).mpr numbered
  refine ⟨doc,loaded,?_,exported_schema h rows,pass,Array.toList_inj.mp same,?_⟩
  · rw [←Array.getElem?_toList,eq]
    rfl
  · intro key
    have iff_ (n) : loaded.byName[key]? = some n ↔ g.byName[key]? = some n := by
      rw [(Codes.read_sound read).index.get,(Codes.read_sound pass).index.get,same]
    cases idx : loaded.byName[key]? with
    | some v => exact ((iff_ v).mp idx).symm
    | none =>
      cases other : g.byName[key]? with
      | none => rfl
      | some v => have := (iff_ v).mpr other; rw [idx] at this; contradiction

/-- Reading a normalized header row reconstructs the physical cell
    and the exact byte count used for its literal view. -/
theorem Valid.archived_bytes (valid : Valid codes fields row) (at_ : i < fields.size)
    (bytes : fields[i]!.encoding = .bytes) (doc : Vive.Source.Declaration) :
    let hex := row.values[i]!
    ∃ data, Grammar.ByteCells.Literal row.source.words.tail[i]! data ∧
      byteValue (.compiled doc) fields[i]! i row.header = .ok hex ∧
      Vive.Core.ByteLiterals.decode (byteToken hex) = .ok data.toArray ∧
      hex.utf8ByteSize/2 = data.length := by
  have meaning := valid.cell at_
  simp only [Meaning,bytes] at meaning
  obtain ⟨data,read,encoded⟩ := meaning
  refine ⟨data,read,?_,?_,?_⟩
  · have live : i < row.values.length := by rw [valid.size]; exact at_
    have cell : row.header.words[i+1]? = some row.values[i]! := by
      change (memberName row.source :: row.values)[i+1]? = _
      simp [getElem?_pos row.values i live,getElem!_pos row.values i live]
    simp [byteValue,cell,pure,Except.pure]
  · rw [encoded,byte_token]
  · rw [encoded,Text.Hex.encoded_size]; omega

end ViveProofs.CodeColumns
