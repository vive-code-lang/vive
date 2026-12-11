-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Spelling.Packed
import ViveProofs.Codes.Spelling.Rows
import ViveProofs.Codes.Lookup.Producer.Span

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

open Lookup.Producer (start)

private def bytes (item : Entry) := item.1.toUTF8.data.toList

private theorem more (rows : List Entry) (init : String × Array Nat) :
    let data := rows.foldl addLabel init
    data.1.toUTF8.data.toList = init.1.toUTF8.data.toList ++ rows.flatMap bytes ∧
      ∃ tail, data.2 = init.2 ++ tail := by
  induction rows generalizing init with
  | nil => exact ⟨by simp,#[],by simp⟩
  | cons row tail ih =>
    obtain ⟨text,ends,last⟩ := ih (addLabel init row)
    rw [List.foldl_cons]
    refine ⟨?_,#[(init.1 ++ row.1).utf8ByteSize] ++ ends,?_⟩
    · rw [text]
      simp [addLabel,concat_bytes,bytes,List.append_assoc]
    · rw [last]
      simp only [addLabel,Array.push_eq_append_singleton,Array.append_assoc]

private theorem fill (rows : List Entry) (init : String × Array Nat)
    (top : init.2.back! = init.1.utf8ByteSize) :
    let data := rows.foldl addLabel init
    data.2.size = init.2.size + rows.length ∧ data.2.back! = data.1.utf8ByteSize := by
  induction rows generalizing init with
  | nil => simp [top]
  | cons row tail ih =>
    have step := ih (addLabel init row) (by simp [addLabel])
    simpa only [List.foldl_cons,List.length_cons,addLabel,Array.size_push,Nat.add_assoc,Nat.add_left_comm,
      Nat.add_comm] using step

private theorem shape (rows : List Entry) :
    let data := labels rows
    data.2.size = rows.length+1 ∧ data.2.back! = data.1.utf8ByteSize ∧
      data.1.toUTF8.data.toList = rows.flatMap bytes := by
  obtain ⟨size,top⟩ := fill rows ("",#[0]) rfl
  refine ⟨by simpa [labels,Nat.add_comm] using size, top,?_⟩
  exact (more ..).1

private theorem endpoint (rows : List Entry) (bound_ : i ≤ rows.length) :
    (labels rows).2[i]? = some (start bytes rows i) := by
  let pre := labels (rows.take i)
  obtain ⟨sz,top,text⟩ := shape (rows.take i)
  have size : pre.2.size = i+1 := by simpa [pre,Nat.min_eq_left bound_] using sz
  have live : i < pre.2.size := by omega
  change pre.2.back! = pre.1.utf8ByteSize at top
  have entry : pre.2[i] = pre.1.utf8ByteSize := by
    simpa [Array.back!,size,getElem!_pos pre.2 i live] using top
  have len : pre.1.utf8ByteSize = start bytes rows i := by
    rw [←width]
    exact congrArg List.length text
  obtain ⟨ends,full⟩ := (more (rows.drop i) pre).2
  have append : (labels rows).2 = pre.2 ++ ends := by
    simpa [pre,labels,←List.foldl_append] using full
  rw [append,Array.getElem?_append_left live,getElem?_pos _ i live,entry,len]

/-- Mathematical little-endian value at the given word index. -/
def packedWord (words : Array UInt8) (width i : Nat) :=
  ((words.toList.drop (i*width)).take width).foldr (fun b n => b.toNat + 256*n) 0

/-- The two decoded endpoint cells bound exactly the spelling's UTF-8 bytes. -/
def SpellingWindow (pool : BytePool) (i : Nat) (name : String) :=
  ∃ offsets payload, Vive.Core.ByteLiterals.decode pool.offsets = .ok offsets ∧
    Vive.Core.ByteLiterals.decode pool.payload = .ok payload ∧
    let lo := packedWord offsets pool.layout.bytes i
    let hi := packedWord offsets pool.layout.bytes (i+1)
    !pool.layout.bigEndian ∧ (i+2)*pool.layout.bytes ≤ offsets.size ∧
      lo ≤ hi ∧ hi ≤ payload.size ∧ (payload.toList.drop lo).take (hi-lo) = name.toUTF8.data.toList

private theorem read_offsets (rows : List Entry) (index : NameIndex)
    (valid : ∀ entry ∈ rows, Grammar.Lexical.Name entry.1)
    (fits : (labels rows).1.utf8ByteSize < 2^64) (hit : rows[i]? = some item) :
    let text := (labels rows).1
    let ends := (labels rows).2
    let layout := index.layout ends.back!
    SpellingWindow ⟨rows.length,layout,BytePool.words ends layout.bytes,"\"" ++ text ++ "\""⟩ i item.1 := by
  let text := (labels rows).1
  let ends := (labels rows).2
  let layout := index.layout ends.back!
  obtain ⟨offsets,encodedKeys⟩ : ∃ data, Vive.Core.ByteLiterals.decode (BytePool.words ends layout.bytes) = .ok data :=
    ⟨_,packed_literal ..⟩
  obtain ⟨count,top,payload⟩ := shape rows
  have size : (rows.flatMap bytes).length = text.utf8ByteSize := by rw [←payload,←width]
  have load (n : Nat) (h : n ≤ text.utf8ByteSize) : !layout.bigEndian ∧ n < 2^(8*layout.bytes) := by
    unfold layout
    rw [top]
    cases index with
    | range => exact index_layout fits h
    | sorted => exact ⟨rfl,Nat.lt_of_le_of_lt h fits⟩
  have read (j : Nat) (bound_ : j ≤ rows.length) :
      packedWord offsets layout.bytes j = start bytes rows j := by
    let n := start bytes rows j
    have bound := Lookup.Producer.start_le bytes rows j
    rw [size] at bound
    have cap : n < 2^64 := Nat.lt_of_le_of_lt bound fits
    exact (packed_at (endpoint rows bound_) cap (load _ bound).2 encodedKeys).2
  refine ⟨_,_,encodedKeys,encoded valid,?_⟩
  have live := (List.getElem?_eq_some_iff.mp hit).1
  dsimp only
  rw [read i (by omega),read (i+1) (by omega),Lookup.Producer.next_start bytes hit]
  refine ⟨(load _ (Nat.le_refl _)).1,?_,by omega,?_,?_⟩
  · rw [packed_length encodedKeys]
    apply Nat.mul_le_mul_right
    change i+2 ≤ (labels rows).2.size
    omega
  · rw [width,←size]
    exact Lookup.Producer.inside bytes hit
  · rw [payload,Lookup.Producer.span bytes hit,Nat.add_sub_cancel_left,List.take_left]
    rfl

theorem Group.spelling_window (model : Group g tokens)
    (fits : g.spellings.2.payload.utf8ByteSize - 2 < 2^64)
    (hit : (NameIndex.arrange g.members).1[i]? = some item) :
    SpellingWindow g.spellings.2 i item.1 := by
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
      SpellingWindow g.spellings.2 pos name := by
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
