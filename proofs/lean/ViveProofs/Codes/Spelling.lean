-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Window
import ViveProofs.Codes.Spelling.Rows

/-! The two literals emitted by nameof contain cumulative endpoints
    and the concatenated UTF-8 spellings in key order. -/
namespace ViveProofs.Codes
open Vive.Surface.Frame
open Grammar.ByteLiterals

private def addLabel (row : String × Array Nat) (item : Entry) :=
  let label := row.1 ++ item.1
  (label,row.2.push label.utf8ByteSize)

private def labels (rows : List Entry) := rows.foldl addLabel ("",#[0])

private theorem pool (g : CodeGroup) :
    let (rows,index) := NameIndex.arrange g.members
    let (text,ends) := labels rows.toList
    let layout := index.layout ends.back!
    g.spellings = (index,⟨rows.size,layout,BytePool.words ends layout.bytes,"\"" ++ text ++ "\""⟩) := by
  rw [CodeGroup.spellings,g.namePool.get.property,NameIndex.pack]
  cases NameIndex.arrange g.members
  simp only [labels,Array.foldl_toList]
  rfl

private theorem raw_body (cs : List Char) (mark : '"' ∉ cs) (slash : '\\' ∉ cs) :
    Body (cs ++ ['"']) (cs.flatMap String.utf8EncodeChar) := by
  induction cs with
  | nil => exact .endMark
  | cons c cs ih =>
    simp at mark slash
    exact .raw (Ne.symm mark.1) (Ne.symm slash.1) (ih mark.2 slash.2)

private theorem clean (rows : List Entry) (c : Char) (invalid : ¬ Grammar.Lexical.Subsequent c false)
    (valid : ∀ entry ∈ rows, Grammar.Lexical.Name entry.1) (r : String × Array Nat)
    (init : c ∉ r.1.toList) : c ∉ (rows.foldl addLabel r).1.toList := by
  induction rows generalizing r with
  | nil => exact init
  | cons row tail ih =>
    rw [List.foldl_cons]
    apply ih (fun x mem => valid x (by simp [mem]))
    change c ∉ r.1.toList ++ row.1.toList
    rw [List.mem_append,not_or]
    exact ⟨init,(valid row (by simp)).excludes invalid⟩

private theorem encoded {rows : List Entry} (valid : ∀ entry ∈ rows, Grammar.Lexical.Name entry.1) :
    let text := (labels rows).1
    Vive.Core.ByteLiterals.decode ("\"" ++ text ++ "\"") = .ok text.toUTF8.data := by
  have notQuote : '"' ∉ (labels rows).1.toList :=
    clean _ _ (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) valid _ (by simp)
  have notSlash : '\\' ∉ (labels rows).1.toList :=
    clean _ _ (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) valid _ (by simp)
  apply decode_iff.mpr
  refine ⟨(labels rows).1.toList ++ ['"'],rfl,?_⟩
  simpa [String.toUTF8] using raw_body _ notQuote notSlash

private theorem width (s : String) : s.toUTF8.data.size = s.utf8ByteSize := by
  change (s.toList.flatMap String.utf8EncodeChar).toArray.size = Text.width s.toList
  simp only [List.size_toArray]
  induction s.toList with
  | nil => rfl
  | cons c cs ih => simp [String.length_utf8EncodeChar,ih]

private theorem concat_bytes (a b : String) :
    (a++b).toUTF8.data.toList = a.toUTF8.data.toList ++ b.toUTF8.data.toList := by
  simp [String.toUTF8,List.flatMap_append]
private theorem concat_size (a b : String) : (a++b).utf8ByteSize = a.utf8ByteSize + b.utf8ByteSize :=
  Text.width_append ..

private def bytes (item : Entry) := item.1.toUTF8.data.toList

private theorem utf8 (rows : List Entry) :
    (String.join (rows.map Prod.fst)).toUTF8.data.toList = rows.flatMap bytes := by
  have scan (pre : String) :
      ((rows.map Prod.fst).foldl (· ++ ·) pre).toUTF8.data.toList = pre.toUTF8.data.toList ++ rows.flatMap bytes := by
    induction rows generalizing pre with
    | nil => simp
    | cons row rest ih => simp only [List.map_cons,List.foldl_cons,ih,concat_bytes,List.flatMap_cons,bytes,List.append_assoc]
  exact scan ""

private theorem length (rows : List Entry) :
    (String.join (rows.map Prod.fst)).utf8ByteSize = (rows.flatMap bytes).length := by
  rw [←width,←utf8]

private theorem read_offsets (rows : List Entry) (index : NameIndex)
    (valid : ∀ entry ∈ rows, Grammar.Lexical.Name entry.1)
    (fits : (labels rows).1.utf8ByteSize < 2^64) (hit : rows[i]? = some item) :
    let text := (labels rows).1
    let ends := (labels rows).2
    let layout := index.layout ends.back!
    ByteWindow ⟨rows.length,layout,BytePool.words ends layout.bytes,"\"" ++ text ++ "\""⟩ i (bytes item) := by
  let text := (labels rows).1
  let ends := (labels rows).2
  let layout := index.layout ends.back!
  have h : ByteWindow.Offsets String.utf8ByteSize (rows.map Prod.fst) (labels rows) := by
    have written := ByteWindow.offsets (width:=String.utf8ByteSize) rfl (rows.map Prod.fst)
    rw [ByteWindow.collect,List.foldl_map] at written
    exact written
  have decoded : Vive.Core.ByteLiterals.decode ("\"" ++ text ++ "\"") = .ok (rows.flatMap bytes).toArray := by
    rw [←utf8,←h.text,Array.toArray_toList]
    exact encoded valid
  have load : !layout.bigEndian ∧ text.utf8ByteSize < 2^(8*layout.bytes) := by
    unfold layout
    rw [h.top]
    cases index with
    | range first step =>
      by_cases hstep : step = 1 <;> simp only [NameIndex.layout, hstep, ↓reduceIte]
      · exact ⟨rfl,fits⟩
      · exact index_layout fits (Nat.le_refl _)
    | sorted => exact ⟨rfl,fits⟩
  exact ByteWindow.of_offsets h length decoded fits layout load hit

theorem Group.spelling_window (model : Group g tokens)
    (fits : g.spellings.2.payload.utf8ByteSize - 2 < 2^64)
    (hit : (NameIndex.arrange g.members).1[i]? = some item) :
    ByteWindow g.spellings.2 i item.1.toUTF8.data.toList := by
  have shape := pool g
  obtain ⟨perm,_⟩ := ordered_members g.members
  cases eq : NameIndex.arrange g.members with
  | mk rows index =>
    rw [eq] at shape perm hit
    have valid (e : Entry) (mem : e ∈ rows.toList) : Grammar.Lexical.Name e.1 :=
      (model.index.legal.bounds e (perm.mem_iff.mp mem)).1
    dsimp only at shape
    rw [shape] at fits ⊢
    have enough : (labels rows.toList).1.utf8ByteSize < 2^64 := by
      simp only [concat_size] at fits
      change 1 + (labels rows.toList).1.utf8ByteSize + 1 - 2 < _ at fits
      omega
    have entry : rows.toList[i]? = some item := by simpa using hit
    exact read_offsets rows.toList index valid enough entry

/-- A declared tag reaches its own spelling in the two decoded
    literals when the compiler chooses arithmetic indexing. -/
theorem Group.regular_window {name : String} (model : Group g tokens) (tag : UInt64)
    (emitted : g.spellings.1 = .range first step)
    (fits : g.spellings.2.payload.utf8ByteSize - 2 < 2^64)
    (assigned : Has tokens name tag.toNat) :
    let distance := tag - first.toUInt64
    let pos := (distance / step.toUInt64).toNat
    pos < g.spellings.2.size ∧ distance % step.toUInt64 = 0 ∧
      ByteWindow g.spellings.2 pos name.toUTF8.data.toList := by
  obtain ⟨bound_,exact_,selected⟩ := (model.named_row tag name emitted).mpr assigned
  refine ⟨bound_,exact_,?_⟩
  let pos := ((tag - first.toUInt64) / step.toUInt64).toNat
  let rows := (NameIndex.arrange g.members).1
  have live : pos < rows.size := by rw [(spelling_order g).2] at bound_; exact bound_
  change rows[pos]!.1 = name at selected
  rw [getElem!_pos rows pos live] at selected
  rw [←selected]
  exact model.spelling_window fits (getElem?_pos rows pos live)

end ViveProofs.Codes
