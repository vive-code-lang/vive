-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Monadic
import ViveProofs.CodeColumns.Scope

namespace ViveProofs.CodeColumns

open Vive.Surface.Frame
open Vive.Surface (Token)

open Vive.Surface.Frame.CodeColumns
open Vive.Source (Line Declaration)
open Vive.Core.Result (bind_ok)

namespace Scope

private theorem last (s : String) (h : s.toList = xs ++ [c]) : s.back = c := by
  have part : Text.Suffix s (Text.width xs) [c] := ⟨xs,congrArg String.mk h,rfl⟩
  have size : s.endPos = ⟨Text.width xs + c.utf8Size⟩ := by
    change String.Pos.mk (Text.width s.toList) = _
    rw [h]
    simp
  rw [String.back,size,part.prev,part.char]

theorem hasType_eq (field ty : String) :
    hasType field ty = field.endsWith (":" ++ ty) := by
  unfold hasType
  dsimp only
  cases found : field.endsWith (":" ++ ty) with
  | false => simp
  | true =>
    obtain ⟨stem,eq⟩ := (Text.endsWith_iff ..).mp found
    rcases List.eq_nil_or_concat (":" ++ ty).toList with nil | ⟨rest,c,tag⟩
    · cases nil
    · rw [List.concat_eq_append] at tag
      have tail : field.toList = (stem ++ rest) ++ [c] := by
        rw [tag,←List.append_assoc] at eq
        exact eq
      simp [last field tail,last _ tag]

private theorem wordType (s : String) : hasType s "word" = s.endsWith ":word" := hasType_eq s "word"
private theorem byteType (s : String) : hasType s "bytes" = s.endsWith ":bytes" := hasType_eq s "bytes"

private def pick (fields : List Field) (site : Line) (e : String × Nat) :=
  item site ((fields.map Prod.snd).toArray[e.2]?.join) e.1

private theorem pick_iff : pick fields site e = .ok text ↔ expand fields e text := by
  rw [pick,item_iff,expand,position]
  simp only [List.getElem?_toArray,List.getElem?_map]
  cases fields[e.2]? <;> rfl

private def insert (locate : Line → Line) (fields : List Field) (row : Line) (acc : Array Line) :
    Except String (ForInStep (Array Line)) := do
  let label :: vs := row.words | invalidCodeRow (locate row) "missing code name"
  let cells ← vs.zipIdx.mapM (pick fields (locate row))
  return .yield (acc.push (line row (label :: cells)))

private theorem insert_iff : insert locate fields row acc = .ok out ↔
    ∃ next, Row fields row next ∧ out = .yield (acc.push next) := by
  unfold insert Row
  cases row.words with
  | nil => simp [invalidCodeRow,Vive.Surface.failAt]
  | cons label vs =>
    have get {ys} : List.mapM (pick fields (locate row)) vs.zipIdx = .ok ys ↔ cells fields vs ys :=
      map_iff (fun _ _ => pick_iff)
    constructor
    · intro h
      obtain ⟨ys,read,last⟩ := bind_ok h
      exact ⟨_,⟨label,vs,ys,rfl,get.mp read,rfl⟩,(Except.ok.inj last).symm⟩
    · rintro ⟨next,⟨_,_,ys,eq,read,rfl⟩,rfl⟩
      cases eq
      dsimp only
      rw [get.mpr read]
      rfl

private theorem rows_iff (xs : List Line) (init : Array Line) :
    forIn xs init (insert locate fields) = .ok out ↔
      ∃ ys, Each (Row fields) xs ys ∧ out.toList = init.toList ++ ys := by
  induction xs generalizing init with
  | nil =>
    constructor
    · intro h; cases Except.ok.inj h; exact ⟨[],.nil,by simp⟩
    · rintro ⟨_,empty,eq⟩
      cases empty
      change Except.ok init = _
      simp at eq; rw [eq]
  | cons x xs ih =>
    rw [List.forIn_cons]
    constructor
    · intro h
      obtain ⟨_,first,tail⟩ := bind_ok h
      obtain ⟨next,entry,rfl⟩ := insert_iff.mp first
      obtain ⟨ys,vs,eq⟩ := (ih _).mp tail
      exact ⟨_,.cons entry vs,by simpa using eq⟩
    · rintro ⟨_,all_,eq⟩
      cases all_ with
      | cons entry vs =>
        rw [insert_iff.mpr ⟨_,entry,rfl⟩]
        exact (ih _).mpr ⟨_,vs,by simpa using eq⟩

private def initial (d : Declaration) (names : List Field) :=
  #[line d.body[0]! ("columns" :: names.map Prod.fst)]

/-- Constant columns occupy their declared indexes during qualification. -/
abbrev filled (d : Declaration) : Declaration :=
  {d with header := {d.header with content := .text (Vive.Surface.Frame.Codes.namedMacro d.header.words)}, body := complete d.body}

theorem filled_name (d : Declaration) : (filled d).header.words[1]! = d.header.words[1]! := by
  change (Vive.Surface.Frame.Codes.namedMacro d.header.words)[1]! = _
  unfold Vive.Surface.Frame.Codes.namedMacro
  split <;> first | rfl | split <;> simp_all

theorem filled_site (d : Declaration) (words : List String) :
    line (filled d).header words = line d.header words := rfl

theorem filled_size (d : Declaration) : (filled d).body.size = (expandMembers d.body).size := by
  change (completeCells (expandMembers d.body)).size = _
  unfold completeCells
  split
  · split <;> simp
  · rfl

theorem filled_eq (schema : Schema d fields) (plain : fields.any (fun field => field.contains '=' || field.endsWith ":bytes") = false)
    (separate : expandMembers d.body = d.body) :
    filled d = {d with header := (filled d).header} := by
  obtain ⟨_,r,h,words,_⟩ := schema
  simp [filled,complete,separate,completeCells,h,words,byteType,plain]

private theorem actual (h : Schema (filled d) fields) (named : fields.any (·.contains '<')) :
    qualify d locate = (do
      let names ← fields.mapM (field (locate (filled d).body[0]!))
      let ys ← forIn ((filled d).body.toList.drop 1) (initial (filled d) names) (insert locate names)
      return {(filled d) with body := ys}) := by
  have tail : ((filled d).body.extract 1 (filled d).body.size).toList = (filled d).body.toList.drop 1 := by
    rw [Array.toList_extract,List.extract]
    apply List.take_of_length_le
    simp
  unfold qualify
  dsimp only
  rw [(schema_iff _).mpr h]
  dsimp only
  simp only [named, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [←tail]
  simp only [Array.forIn_toList,List.unzip_eq_map,Vive.Analysis.Indexed.mapIdxM_list]
  rfl

theorem unchanged (h : ∀ fields, Schema (filled d) fields →
    fields.any (·.contains '<') = false ∧ fields.any (·.endsWith ":word") = false) :
    qualify d locate = .ok (filled d) := by
  unfold qualify
  dsimp only
  cases s : schema? (filled d) with
  | none => rfl
  | some fields => simp [wordType,h _ ((schema_iff _).mp s)]; rfl

/-- A full-width alias without a family annotation changes only the schema.
    Every data row keeps the same location and cells. -/
theorem alias_iff (h : Schema (filled d) fields) (plain : fields.any (·.contains '<') = false)
    (full : fields.any (·.endsWith ":word")) :
    qualify d locate = .ok out ↔ ∃ names, Each Assign fields names ∧
      out = {(filled d) with
        body := (filled d).body.set! 0 (line (filled d).body[0]! ("columns" :: names.map Prod.fst))} := by
  unfold qualify
  dsimp only
  rw [(schema_iff _).mpr h]
  dsimp only
  simp only [wordType, plain, full, Bool.false_or, Bool.not_false, ↓reduceIte, pure_bind, List.unzip_eq_map]
  constructor
  · intro ok
    obtain ⟨names,head_,done_⟩ := bind_ok ok
    exact ⟨names,(map_iff (fun _ _ => field_iff)).mp head_,(Except.ok.inj done_).symm⟩
  · rintro ⟨names,head_,rfl⟩
    change (fields.mapM (field (locate (filled d).body[0]!)) >>= _) = _
    rw [(map_iff (fun _ _ => field_iff)).mpr head_]
    rfl

/-- The exact output declaration, including every original row’s
    location, follows from matching each column to its original index. -/
theorem qualify_iff (h : Schema (filled d) fields) (named : fields.any (·.contains '<')) :
    qualify d locate = .ok out ↔ Matrix (filled d) fields out := by
  rw [actual h named]
  have spec {names} : fields.mapM (field (locate (filled d).body[0]!)) = .ok names ↔ Each Assign fields names :=
    map_iff (fun _ _ => field_iff)
  constructor
  · intro ok
    obtain ⟨names,head_,rest⟩ := bind_ok ok
    obtain ⟨all_,ok_,eq⟩ := bind_ok rest
    obtain ⟨ys,values,data⟩ := (rows_iff ..).mp ok_
    cases Except.ok.inj eq
    have rows : all_ = (line (filled d).body[0]! ("columns" :: names.map Prod.fst) :: ys).toArray := by
      simpa [initial] using congrArg List.toArray data
    exact ⟨names,ys,spec.mp head_,values,by rw [rows]⟩
  · rintro ⟨names,ys,read,entries,rfl⟩
    rw [spec.mpr read]
    simp only [bind,Except.bind]
    let data := (line (filled d).body[0]! ("columns" :: names.map Prod.fst) :: ys).toArray
    have full : forIn ((filled d).body.toList.drop 1) (initial (filled d) names) (insert locate names) = .ok data :=
      (rows_iff ..).mpr ⟨ys,entries,rfl⟩
    rw [full]
    rfl

end Scope

end ViveProofs.CodeColumns
