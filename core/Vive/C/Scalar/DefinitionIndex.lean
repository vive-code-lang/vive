-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Definitions

/-! Parse a translation unit once for a group validator. The index
    retains the original text and selects the same first declaration
    for every symbol, including an absent or multiply defined symbol. -/
namespace Vive.C.Scalar

private def readEach (read : String → Option α) (texts : List String) :=
  texts.filterMap fun text => (read text).map (text,·)

structure DefinitionIndex (read : String → Option α) (texts : List String) where
  entries : List (String × α)
  complete : entries = readEach read texts

namespace DefinitionIndex
variable {read : String → Option α} {texts : List String} (t : DefinitionIndex read texts)

def prepare (read : String → Option α) (texts : List String) : DefinitionIndex read texts :=
  ⟨readEach read texts,rfl⟩

def find (name : α → String) (symbol : String) :=
  t.entries.find? (fun entry => name entry.2 == symbol)

theorem selected (hit : t.find name sym = some row) :
    row.1 ∈ texts ∧ read row.1 = some row.2 ∧ name row.2 = sym := by
  have named : name row.2 = sym := by simpa using List.find?_some hit
  have member := List.mem_of_find?_eq_some hit
  rw [t.complete] at member
  obtain ⟨_,present,got⟩ := List.mem_filterMap.mp member
  obtain ⟨_,parsed,rfl⟩ := Option.map_eq_some'.mp got
  exact ⟨present,parsed,named⟩

def get (name : α → String) (sym : String) := (t.find name sym).map Prod.snd

theorem first (name : α → String) (sym : String) :
    t.get name sym = texts.findSome? fun text => (read text).filter (fun w => name w == sym) := by
  rw [get,find,t.complete,readEach,←List.head?_filter,List.filter_filterMap,List.head?_filterMap,List.map_findSome?]
  congr 1
  funext text
  simp only [Function.comp_apply]
  cases read text with
  | none => rfl
  | some w => cases h : name w == sym <;> simp [Option.filter,h]

def worker {read : String → Option (Worker B V)} (index : DefinitionIndex read texts) (sym : String) :
    Option {d : Worker.DefinitionWith read texts sym // index.get (·.name) sym = some d.worker} :=
  match h : index.find (·.name) sym with
  | none => none
  | some row =>
    let proof := index.selected h
    let d : Worker.DefinitionWith read texts sym := ⟨row.1,row.2,proof.1,proof.2.1,proof.2.2⟩
    some ⟨d,by rw [get,h]; rfl⟩

end DefinitionIndex

namespace Worker
abbrev Index := DefinitionIndex Parser.parseWorker
variable {read : String → Option (Worker B V)} {texts : List String} (t : DefinitionIndex read texts)

theorem indexedWith (sym : String) : t.get (·.name) sym = resolveWith read texts sym := by
  rw [DefinitionIndex.first]
  generalize texts = seq
  induction seq with
  | nil => rfl
  | cons text xs ih =>
    rw [resolveWith_cons,←ih]
    cases h : (read text).filter (·.name == sym) <;> simp [h]

def locateIndexedWith (sym : String) :
    Option {d : DefinitionWith read texts sym // resolveWith read texts sym = some d.worker} :=
  (t.worker sym).map fun ⟨d,h⟩ => ⟨d,(indexedWith t sym).symm.trans h⟩

theorem indexed (t : Index texts) (sym : String) : t.get (·.name) sym = resolve texts sym := indexedWith t sym

def locateIndexed (t : Index texts) (sym : String) :
    Option {d : Definition texts sym // resolve texts sym = some d.worker} :=
  locateIndexedWith t sym

end Worker
end Vive.C.Scalar
