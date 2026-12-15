-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Canonical

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Source (Line Declaration)

open CodeGroup.header (row)

private theorem window (xs : Array Entry) (i n : Nat) :
    xs.foldr (fun m rest => render m :: rest) [] (i+n) i =
      ((xs.toList.map render).drop i).take n := by
  rw [Array.foldr,Array.foldrM_start_stop]
  change (xs.extract i (i+n)).foldr (fun m rest => render m :: rest) [] = _
  rw [←Array.foldr_toList,←List.map_eq_foldr]
  simp [Array.toList_extract,List.map_take,List.map_drop,Nat.add_sub_cancel_left]

private theorem fold_names (g : CodeGroup) (rows : List Line) (s : Array Line × Nat) :
    names (rows.foldl (row g) s).1 = names s.1 ++
      ((g.members.toList.map render).drop s.2).take (rows.flatMap Line.words).length := by
  induction rows generalizing s with
  | nil => simp
  | cons line rows ih =>
    rw [List.foldl_cons,ih]
    simp only [row,toString,String.append_empty,String.empty_append]
    erw [window]
    simp [names,Vive.Source.Line.words,Vive.Source.Instruction.words,List.take_add,List.drop_drop]

theorem Group.length (h : Group g raw) : g.members.size = raw.length := by
  obtain ⟨_,_,parsed⟩ := h.numbered
  obtain ⟨more,eq,len⟩ := parsed.retains
  have := congrArg List.length eq
  simpa [len] using this

/-- When any explicit member occurs, the archived declaration spells every
    resolved tag in decimal, even when the author used hexadecimal. -/
theorem canonical_header {d : Declaration} {g : CodeGroup} (h : Group g (names d.body))
    (explicit : d.body.any (fun line => line.words.any (·.contains '='))) :
    names (g.header d).body = g.members.toList.map render := by
  simp only [CodeGroup.header,explicit,Bool.not_true,Bool.false_eq_true,↓reduceIte,←Array.foldl_toList,fold_names]
  change [] ++ (g.members.toList.map render).take (names d.body).length = _
  rw [←h.length,List.take_of_length_le (by simp),List.nil_append]

private theorem original {d : Declaration} {g : CodeGroup} : (g.header d).header = d.header := by
  unfold CodeGroup.header
  split <;> rfl

theorem archive_numbered {d : Declaration} {g : CodeGroup} (h : Group g (names d.body)) :
    Numbered (names (g.header d).body) g.members.toList := by
  cases explicit : d.body.any (fun row => row.words.any (·.contains '=')) with
  | true => rw [canonical_header h explicit]; exact h.numbered.canonical
  | false =>
    simp only [CodeGroup.header,explicit,Bool.not_false,↓reduceIte]
    exact h.numbered

/-- Re-reading a declaration's exported header reconstructs its exact ordered
    entries. The new dictionary has the same lookup at every key. -/
theorem archive_roundtrip {d : Declaration} (head : d.header.words = "codes" :: f :: opts)
    (pass : Codes.declare prior d = .ok (cs,g)) (input : Codes) :
    ∃ loaded group, Codes.declare input (g.header d) = .ok (loaded,group) ∧
      group.members = g.members ∧ ∀ k, lookup loaded f k = lookup cs f k := by
  obtain ⟨legal,model,scope⟩ := declared head pass
  have same : (g.header d).header.words = "codes" :: f :: opts := by rw [original,head]
  obtain ⟨loaded,b,read,eq⟩ := (declare_iff (prior := input) same).mpr ⟨legal,archive_numbered model⟩
  obtain ⟨_,model',scope'⟩ := declared same read
  refine ⟨loaded,b,read,Array.toList_inj.mp eq,?_⟩
  intro k
  simp only [lookup,group?,scope,scope',Std.HashMap.getElem?_insert_self]
  change b.byName[k]? = g.byName[k]?
  have iff_ (n : Nat) : b.byName[k]? = some n ↔ g.byName[k]? = some n := by
    rw [model'.index.get,model.index.get,eq]
  cases h : b.byName[k]? with
  | some n => exact ((iff_ n).mp h).symm
  | none =>
    cases x : g.byName[k]? with
    | none => rfl
    | some n => have := (iff_ n).mpr x; rw [h] at this; contradiction

end ViveProofs.Codes
