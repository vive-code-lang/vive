-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Projection

import ViveProofs.Text.Split

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

open Vive.Source (Declaration Line)

private def key (raw : String) := (raw.splitOn "=").head!

private theorem key_assigned (h : Codes.Assigned raw n k v) : key raw = k := by
  unfold Codes.Assigned at h
  by_cases explicit : raw.contains '='
  · rw [if_pos explicit] at h
    obtain ⟨_,_,eq,_⟩ := h
    unfold key
    rw [eq]
    rfl
  · rw [if_neg explicit] at h
    have theKey : raw.splitOn "=" = [raw] := (Text.splitOn_one raw '=').mpr
      ⟨rfl, fun mem => explicit ((Text.contains_iff ..).mpr mem)⟩
    unfold key
    rw [theKey]
    exact h.1.symm

private theorem key_list (h : Codes.Reads xs n raw ys m) :
    ys.map Prod.fst = xs.map Prod.fst ++ raw.map key := by
  induction h with
  | done => simp
  | member assigned _ _ ih => simpa [key_assigned assigned] using ih

private theorem rowKeys (rows : List Line) (valid : ∀ row ∈ rows, row.words ≠ []) :
    ((rows.flatMap fun row => row.words.take 1).map key) = rows.map memberName := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨full,each⟩ := List.forall_mem_cons.mp valid
    cases form : x.words with
    | nil => contradiction
    | cons k vals =>
      simp [form,ih each,memberName,key]
      rfl

private theorem dense_index (h : Dense g) :
    (k,i) ∈ g.members.toList ↔ (g.members.toList.map Prod.fst)[i]? = some k := by
  simp only [List.getElem?_map,Array.getElem?_toList]
  constructor
  · intro mem
    obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at read
    obtain ⟨bound,item⟩ := Array.getElem?_eq_some_iff.mp read
    have eq := h j bound
    rw [item] at eq
    change i = j at eq
    subst j
    rw [read]
    rfl
  · intro matched
    cases entry : g.members[i]? with
    | none => rw [entry] at matched; contradiction
    | some pair =>
      rw [entry] at matched
      have name : pair.1 = k := Option.some.inj matched
      obtain ⟨bound,item⟩ := Array.getElem?_eq_some_iff.mp entry
      have eq := h i bound
      rw [item] at eq
      have same : pair = (k,i) := Prod.ext name eq
      rw [same] at entry
      exact List.mem_of_getElem? (by simpa using entry)

theorem numbered_names (h : Schema d layout) (numbered : Codes.Numbered (Codes.names (vocabulary d).body) entries)
    (filled : ∀ row ∈ d.body.toList.drop 1, row.words ≠ []) :
    entries.map Prod.fst = (d.body.toList.drop 1).map memberName := by
  obtain ⟨_,_,raw⟩ := numbered
  have keys := key_list raw
  rw [vocabulary_names h,rowKeys _ filled] at keys
  exact keys

theorem keys_eq (h : Schema d layout)
    (read : CodeGroup.read (vocabulary d).header (vocabulary d).body = .ok g)
    (emitted : elaborate codes d locate = .ok decls) :
    g.members.toList.map Prod.fst = (d.body.toList.drop 1).map memberName := by
  obtain ⟨_,parsed,_⟩ := bind_ok emitted
  obtain ⟨rows,valid,_⟩ := materialized h parsed emitted
  apply numbered_names h (Codes.read_sound read).numbered
  intro row mem
  rw [←valid.1] at mem
  obtain ⟨m,hit,rfl⟩ := List.mem_map.mp mem
  exact (valid.2 m hit).1

private theorem unmarked (valid : Grammar.Lexical.Name k) : k.contains '=' = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have no := valid.excludes (c := '=') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  exact no ((Text.contains_iff ..).mp bad)

private theorem implicit_keys (h : Codes.Reads xs n raw ys stop) (start : n = xs.length)
    (dense : ∀ (k : String) (i j : Nat), ys[j]? = some (k,i) → i = j) :
    Codes.Reads xs n (raw.map key) ys stop := by
  induction h with
  | done => exact .done
  | @member raw n k i xs _ ys _ assigned fresh rest ih =>
    obtain ⟨more,eq,_⟩ := rest.retains
    have id := dense k i xs.length (by simp [eq])
    rw [List.map_cons,key_assigned assigned]
    refine .member ?_ fresh (ih (by simp [id]) dense)
    simp [Codes.Assigned,unmarked fresh.1,id,start]

theorem dense_numbering (group : Codes.Group g raw) (declared : Dense g) :
    Codes.Numbered (g.members.toList.map Prod.fst) g.members.toList := by
  obtain ⟨full,_,read⟩ := group.numbered
  have names := key_list read
  rw [names]
  refine ⟨full,_,implicit_keys read rfl ?_⟩
  intro k i j idx
  rw [Array.getElem?_toList] at idx
  obtain ⟨bound,hit⟩ := Array.getElem?_eq_some_iff.mp idx
  have at_ := declared j bound
  rw [hit] at at_
  exact at_

/-- The tag of every admitted name is exactly its row index in the
    generated attribute tables. Source row zero contains the schema. -/
theorem index_iff (h : Schema d layout)
    (read : CodeGroup.read (vocabulary d).header (vocabulary d).body = .ok g)
    (approved : header g d locate = .ok d) (emitted : elaborate codes d locate = .ok decls) :
    g.byName[name]? = some i ↔ ∃ src, d.body[i+1]? = some src ∧ memberName src = name := by
  have group := Codes.read_sound read
  have keys := keys_eq h read emitted
  rw [group.index.get,dense_index ((header_iff g h).mp approved).2,keys]
  simp [List.getElem?_drop,Nat.add_comm]

end ViveProofs.CodeColumns
