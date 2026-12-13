-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Header
import Vive.Surface.Frame.VariantCodes

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

def Implicit (tokens : List String) : Prop := ∀ t ∈ tokens, t.contains '=' = false

private def series (n : Nat) : List String → List Entry
  | [] => []
  | k::xs => (k,n) :: series (n+1) xs

private theorem series_at (start : Nat) (ks : List String) :
    (k,i) ∈ series start ks ↔ ∃ j, ks[j]? = some k ∧ i = start+j := by
  induction ks generalizing start with
  | nil => simp [series]
  | cons x xs ih =>
    rw [series,List.mem_cons,ih]
    constructor
    · rintro (eq | ⟨j,hit,rfl⟩)
      · cases eq
        exact ⟨0,rfl,rfl⟩
      · exact ⟨j+1,hit,by omega⟩
    · rintro ⟨_ | j,hit,rfl⟩
      · exact .inl (by cases hit; rfl)
      · exact .inr ⟨j,hit,by omega⟩

private theorem in_order (parsed : Reads xs start raw out stop) (plain : Implicit raw) :
    out = xs ++ series start raw := by
  induction parsed with
  | done => simp [series]
  | @member t _ _ _ _ _ _ _ assign _ _ ih =>
    simp [Assigned,plain t (by simp)] at assign
    obtain ⟨rfl,rfl⟩ := assign
    simpa [series] using ih (fun t mem => plain t (List.mem_cons_of_mem _ mem))

/-- Without explicit assignments, each value is its zero-based position. -/
theorem ordinal {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: f :: opts)
    (ok : Codes.add prior d = .ok out) (plain : Implicit (names d.body)) (key : String) (n : Nat) :
    lookup out f key = some n ↔ (names d.body)[n]? = some key := by
  obtain ⟨g,scope,model⟩ := family head ok
  obtain ⟨_,_,read⟩ := model.numbered
  simp only [lookup,scope,Option.bind,model.index.get,in_order read plain,List.nil_append,series_at]
  simp

private def Indexes (table : Std.HashMap String Nat) (rows : List Entry) :=
  (∀ key n, table[key]? = some n ↔ (key,n) ∈ rows) ∧
  ∀ entry ∈ rows, Grammar.Lexical.Name entry.1 true

private theorem variantSeries {family : String} (arms : List (List String)) (table : Std.HashMap String Nat)
    (rows : Array Entry) (idx : Indexes table rows.toList)
    (read : CodeGroup.variant?.go family arms table rows = some g) :
    g.family = family ∧ g.attributes = none ∧ Indexes g.byName g.members.toList ∧
      g.members.toList = rows.toList ++ series rows.size (arms.filterMap List.head?) := by
  induction arms generalizing table rows with
  | nil =>
    rw [CodeGroup.variant?.go] at read
    split at read <;> try contradiction
    cases read
    exact ⟨rfl,rfl,idx,by simp [series]⟩
  | cons arm arms ih =>
    cases arm with
    | nil => cases read
    | cons key fields =>
      rw [CodeGroup.variant?.go] at read
      split at read <;> try contradiction
      rename_i accepted
      obtain ⟨valid,fresh⟩ := Bool.and_eq_true_iff.mp accepted
      have absent : key ∉ table := by simpa [Std.HashMap.mem_iff_contains] using fresh
      have next : Indexes (table.insert key rows.size) (rows.push (key,rows.size)).toList := by
        constructor
        · intro k i
          rw [Std.HashMap.getElem?_insert,Array.push_toList,List.mem_append,←idx.1]
          by_cases eq : key = k
          · subst k
            simp [Std.HashMap.getElem?_eq_none absent,eq_comm]
          · simp [eq,Ne.symm eq]
        · intro x member
          rw [Array.push_toList,List.mem_append,List.mem_singleton] at member
          rcases member with old | rfl
          · exact idx.2 _ old
          · exact (Grammar.Lexical.name_iff key true).mp valid
      obtain ⟨named,plain,index,ordered⟩ := ih _ _ next read
      exact ⟨named,plain,index,by simpa [series] using ordered⟩

/-- A variant's member name resolves to its position among the declared case labels. -/
theorem caseOrdinals {family : String} (read : CodeGroup.variant? family arms = some g) :
    g.family = family ∧ g.attributes = none ∧ (∀ entry ∈ g.members.toList, Grammar.Lexical.Name entry.1 true) ∧
      ∀ (key : String) (n : Nat), g.byName[key]? = some n ↔ (arms.filterMap List.head?)[n]? = some key := by
  obtain ⟨named,plain,index,ordered⟩ := variantSeries arms {} #[] (by simp [Indexes]) read
  refine ⟨named,plain,index.2,?_⟩
  intro k i
  rw [index.1,ordered]
  simp [series_at]

end ViveProofs.Codes
