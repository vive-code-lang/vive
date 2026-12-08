-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Text

/-! Positional binding inserts only the actual arguments of the
    application. Even repeated names cannot introduce a line break. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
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

end Lines

end ViveProofs.Parser.Family
