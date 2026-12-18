-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Substitution.Columns
import ViveProofs.Parser.Family.Lines.Text

/-! Positional binding inserts only the actual arguments of the
    application. Even repeated names cannot introduce a line break. -/
namespace ViveProofs.Parser.Family
namespace Lines
open Std (HashMap)

def Environment (env : HashMap String String) := ∀ (key v : String), env[key]? = some v → Single v

theorem Environment.erase (h : Environment env) (k : String) : Environment (env.erase k) := by
  intro key w eq
  rw [HashMap.getElem?_erase] at eq
  split at eq
  · cases eq
  · exact h _ _ eq

theorem Environment.insert (h : Environment env) (k : String) (a : Single v) : Environment (env.insert k v) := by
  intro key w eq
  rw [HashMap.getElem?_insert] at eq
  split at eq
  · cases Option.some.inj eq; exact a
  · exact h _ _ eq

theorem many {xs : List (String × String)} (h : Environment env) (values : ∀ x ∈ xs, Single x.2) :
    Environment (env.insertMany xs) := by
  induction xs generalizing env with
  | nil => simpa
  | cons item xs ih =>
    obtain ⟨n,v⟩ := item
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp values
    rw [HashMap.insertMany_cons]
    exact ih (h.insert n one) rest

theorem environment (names : List String) (h : Written values) :
    Environment (HashMap.ofList (names.zip values)) := by
  apply many (env:={}) (by intro k v eq; simp at eq)
  rintro ⟨k,v⟩ mem
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  exact h.value (List.getElem?_zip_eq_some.mp hi).2

theorem selectedColumns (names : Array String) {values : Array String} (h : Written values.toList)
    (valid : Environment env) :
    Environment (env.insertMany (Vive.Surface.Frame.Substitution.columns names values)) := by
  apply many valid
  rintro ⟨k,v⟩ mem
  exact h _ (List.of_mem_zip (List.mem_filter.mp mem).1).2

open Vive.Surface.Frame.Substitution (text)
open Diagnostics.Substitution (Segment text_eq parts parts_source parts_symbol)

def Inserted (ps : List Segment) := ∀ p ∈ ps, ∀ v, p.value? = some v → Single v

theorem Inserted.output (h : Inserted ps) (src : '\n' ∉ ps.flatMap Segment.original) :
    '\n' ∉ ps.flatMap Segment.output := by
  intro found
  obtain ⟨seg,hit,where_⟩ := List.mem_flatMap.mp found
  unfold Segment.output at where_
  cases state : seg.value? <;> rw [state] at where_
  · exact src (List.mem_flatMap.mpr ⟨seg,hit,where_⟩)
  · exact h _ hit _ state where_

theorem interpolated {name : String} (bindings : Environment env)
    (hit : Vive.Surface.Frame.Substitution.interpolation env name embedded = some word) : Single word := by
  obtain ⟨cell,key,rfl⟩ := Diagnostics.Substitution.interpolation_keys hit
  have one : Single cell := bindings _ _ key
  unfold Vive.Surface.Frame.Substitution.spelling
  split
  · cases Vive.Surface.Frame.integerCell? cell <;> first | exact one | exact integer _
  · exact one

theorem replaced (scope : Environment env) (hit : Diagnostics.Substitution.Replaced env raw v) : Single v := by
  cases hit with
  | bare _ hit => exact scope _ _ hit
  | quoted _ _ hit =>
    exact scope _ _ (Diagnostics.Substitution.quoted_keys hit)
  | braced _ hit =>
    have clean := interpolated scope hit
    unfold Vive.Surface.Frame.Substitution.renderHole
    split
    · exact (Single.append (by decide) clean).append (by decide)
    · exact clean

theorem displayed (scope : Environment env)
    (hit : ∃ raw, Diagnostics.Substitution.Replaced env cs raw ∧ v = Diagnostics.Substitution.displayed digits raw) :
    Single v := by
  obtain ⟨_,raw,rfl⟩ := hit
  have clean := replaced scope raw
  unfold Diagnostics.Substitution.displayed
  split
  · cases Vive.Surface.Frame.primitiveCell? _ <;> first | exact clean | exact integer _
  · exact clean

theorem scanned (origin : Vive.Surface.Frame.RowOrigin) (clean : Single s) (scope : Environment env) :
    Single (Vive.Surface.Frame.Substitution.scan s env 0 0 ⟨"",origin⟩).text := by
  change '\n' ∉ (Vive.Surface.Frame.Substitution.scan s env 0 0 ⟨"",origin⟩).text.data
  rw [Diagnostics.Substitution.scan_eq,Diagnostics.Substitution.fold_text]
  have terms : Inserted (parts env s.toList .bare origin.fragment origin.role.label?) := by
    intro p mem v eq
    exact displayed scope (parts_symbol _ _ mem eq)
  exact terms.output (by rw [parts_source]; exact clean)

theorem substituted_text (clean : Single s) (scope : Environment env) : Single (text s env) :=
  scanned _ clean scope

end Lines

end ViveProofs.Parser.Family
