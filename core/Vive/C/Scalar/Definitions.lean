-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Parser

/-! Lookup of a named scalar function in emitted definition texts. -/
namespace Vive.C.Scalar.Worker

structure DefinitionWith (read : String → Option (Worker B V)) (texts : List String) (symbol : String) where
  text : String
  worker : Worker B V
  member : text ∈ texts
  parsed : read text = some worker
  named : worker.name = symbol

@[specialize] def locateWith (read : String → Option (Worker B V)) (symbol : String) (texts : List String) :
    Option (DefinitionWith read texts symbol) :=
  texts.attach.findSome? fun ⟨text,member⟩ =>
    match parsed : read text with
    | none => none
    | some w => if same : w.name = symbol then some ⟨text,w,member,parsed,same⟩ else none

abbrev Definition := DefinitionWith Parser.parseWorker

def locate := locateWith Parser.parseWorker

def resolve (texts : List String) (symbol : String) := (locate symbol texts).map (·.worker)

abbrev Resolver := String → Option Worker

def resolveWith (read : String → Option (Worker B V)) (texts : List String) (symbol : String) :=
  (locateWith read symbol texts).map (·.worker)

def physical (texts : List String) : Resolver := resolveWith Parser.parsePhysical texts

theorem resolveWith_first (read : String → Option (Worker B V)) (texts : List String) (sym : String) :
    resolveWith read texts sym = texts.findSome? fun text => (read text).filter (·.name == sym) := by
  rw [resolveWith,locateWith,List.map_findSome?]
  conv => rhs; rw [←List.unattach_attach (l := texts),List.unattach,List.findSome?_map]
  congr 1
  funext ⟨text,mem⟩
  simp only [Function.comp_apply]
  split <;> simp_all [Option.filter]

theorem resolveWith_cons {read : String → Option (Worker B V)} (text : String) (xs : List String) (symbol : String) :
    Worker.resolveWith read (text :: xs) symbol =
      ((read text).filter (·.name == symbol) <|> Worker.resolveWith read xs symbol) := by
  rw [resolveWith_first,resolveWith_first,List.findSome?_cons]
  cases (read text).filter (·.name == symbol) <;> rfl

end Vive.C.Scalar.Worker
