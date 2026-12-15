-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Monadic
import ViveProofs.CodeColumns.Scope

namespace ViveProofs.CodeColumns

open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Source (Line Declaration)
open Vive.Core.Result (bind_ok)

namespace Scope
open Vive.Surface.Frame.CodeColumns.qualify (field item)

private def pick (fields : List Field) (site : Line) (e : String × Nat) :=
  item id site ((fields.map Prod.snd).toArray[e.2]?.join) e.1

private theorem pick_iff : pick fields site e = .ok text ↔ expand fields e text := by
  rw [pick,item_iff,expand,position]
  simp only [List.getElem?_toArray,List.getElem?_map]
  cases fields[e.2]? <;> rfl

private def read (locate : Line → Line) (fields : List Field) (row : Line) : Except String Line := do
  let label :: vs := row.words | invalidCodeRow (locate row) "missing code name"
  let cells ← vs.zipIdx.mapM (pick fields (locate row))
  return line row (label :: cells)

private theorem read_iff : read locate fields row = .ok next ↔ Row fields row next := by
  unfold read Row
  cases row.words with
  | nil => simp [invalidCodeRow,Vive.Surface.failAt]
  | cons label vs =>
    have get {ys} : List.mapM (pick fields (locate row)) vs.zipIdx = .ok ys ↔ cells fields vs ys :=
      map_iff (fun _ _ => pick_iff)
    cases pass : vs.zipIdx.mapM (pick fields (locate row)) <;>
      simp [and_assoc,←get,pass,bind,Except.bind,pure,Except.pure,eq_comm]

private theorem map_rows {body : Array Line} (full : body[0]? = some site)
    (header : Line) (next : Line → Except String Line) :
    body.mapIdxM (fun i row => if i == 0 then pure header else next row) =
      (do let rows ← (body.toList.drop 1).mapM next; return (header :: rows).toArray) := by
  have tail (xs : List Line) (k : Nat) :
      (xs.zipIdx (k+1)).mapM (fun (x,i) => if i == 0 then pure header else next x) = xs.mapM next := by
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih => rw [List.zipIdx_cons,List.mapM_cons,List.mapM_cons,ih]; simp
  rcases body with ⟨_ | ⟨x,xs⟩⟩
  · cases full
  · rw [List.mapIdxM_toArray,Vive.Analysis.Indexed.mapIdxM_list,List.zipIdx_cons,List.mapM_cons]
    rw [tail xs 0]; simp [bind_assoc]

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
  simp [filled,complete,separate,completeCells,h,words,plain]

private theorem actual (h : Schema (filled d) fields) (named : fields.any (·.contains '<')) :
    qualify d locate = (do
      let names ← fields.mapM (field (locate (filled d).body[0]!))
      let rows ← ((filled d).body.toList.drop 1).mapM (read locate names)
      return {(filled d) with body := (line (filled d).body[0]! ("columns" :: names.map Prod.fst) :: rows).toArray}) := by
  unfold qualify
  dsimp only
  rw [(schema_iff _).mpr h]
  dsimp only
  simp only [named,Bool.true_or,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind,List.unzip_eq_map,
    Vive.Analysis.Indexed.mapIdxM_list]
  obtain ⟨_,_,hit,_⟩ := h
  simp only [map_rows hit,bind_assoc,pure_bind]
  rfl

theorem unchanged (h : ∀ fields, Schema (filled d) fields →
    fields.any (·.contains '<') = false ∧ fields.any (·.endsWith ":word") = false) :
    qualify d locate = .ok (filled d) := by
  unfold qualify
  dsimp only
  cases s : schema? (filled d) with
  | none => rfl
  | some fields => simp [h _ ((schema_iff _).mp s)]; rfl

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
  simp only [plain, full, Bool.false_or, Bool.not_false, ↓reduceIte, pure_bind, List.unzip_eq_map]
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
    obtain ⟨rows,more,done_⟩ := bind_ok rest
    exact ⟨names,rows,spec.mp head_,(map_iff (fun _ _ => read_iff)).mp more,(Except.ok.inj done_).symm⟩
  · rintro ⟨names,ys,head_,entries,rfl⟩
    rw [spec.mpr head_]
    simp only [bind,Except.bind]
    rw [(map_iff (fun _ _ => read_iff)).mpr entries]
    rfl

end Scope

end ViveProofs.CodeColumns
