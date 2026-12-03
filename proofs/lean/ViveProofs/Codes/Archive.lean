-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Canonical

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

open Vive.Source (Line Declaration)

private abbrev State := MProd (Array Line) Nat

private def row (g : CodeGroup) (s : State) (line : Line) : State :=
  let stop := s.snd + line.words.length
  let members := (g.members.extract s.snd stop).toList.map render
  ⟨s.fst.push {line with content := .text members},stop⟩

private theorem body_eq (g : CodeGroup) (d : Declaration)
    (h : d.body.any fun line => line.words.any (·.contains '=')) :
    (g.header d).body = (d.body.foldl (row g) ⟨#[],0⟩).fst := by
  unfold CodeGroup.header
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,pure_bind,Array.forIn_pure_yield_eq_foldl]
  simp only [toString, String.append_empty, String.empty_append,Id.run]
  rfl

private theorem row_names (g : CodeGroup) (s : State) (line : Line) :
    names (row g s line).fst =
      names s.fst ++ (g.members.extract s.snd (s.snd + line.words.length)).toList.map render := by
  simp [names,row,Vive.Source.Line.words,Vive.Source.Instruction.words]

private theorem fold_names (g : CodeGroup) (rows : List Line) (s : State) :
    names (rows.foldl (row g) s).fst = names s.fst ++
      (g.members.extract s.snd (s.snd+(rows.flatMap Line.words).length)).toList.map render := by
  induction rows generalizing s with
  | nil => simp
  | cons line rows ih =>
    rw [List.foldl_cons,ih,row_names]
    simp only [row, List.flatMap_cons,List.length_append,← Nat.add_assoc]
    rw [List.append_assoc, ← List.map_append, ← Array.toList_append (xs := g.members.extract s.snd (s.snd + line.words.length)), Array.extract_append_extract]
    simp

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
  rw [body_eq _ _ explicit, ← Array.foldl_toList, fold_names]
  change [] ++ (g.members.extract 0 (0 + (names d.body).length)).toList.map render = _
  simp [← h.length]

private theorem original {d : Declaration} {g : CodeGroup} : (g.header d).header = d.header := by
  unfold CodeGroup.header
  split
  · rfl
  · simp only [pure_bind, Array.forIn_pure_yield_eq_foldl,Id.run]
    rfl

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
