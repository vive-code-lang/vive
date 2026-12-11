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

def locateWith (read : String → Option (Worker B V)) (symbol : String) :
    (texts : List String) → Option (DefinitionWith read texts symbol)
  | [] => none
  | text :: texts => do
    match parsed : read text with
    | some w =>
      if same : w.name = symbol then return ⟨text,w,.head _,parsed,same⟩
    | none => pure ()
    let d ← locateWith read symbol texts
    return ⟨d.text,d.worker,.tail _ d.member,d.parsed,d.named⟩

abbrev Definition := DefinitionWith Parser.parseWorker

def locate := locateWith Parser.parseWorker

def resolve (texts : List String) (symbol : String) := (locate symbol texts).map (·.worker)

abbrev Resolver := String → Option Worker

def resolveWith (read : String → Option (Worker B V)) (texts : List String) (symbol : String) :=
  (locateWith read symbol texts).map (·.worker)

def physical (texts : List String) : Resolver := resolveWith Parser.parsePhysical texts

theorem resolveWith_cons {read : String → Option (Worker B V)} (text : String) (xs : List String) (symbol : String) :
    Worker.resolveWith read (text :: xs) symbol =
      ((read text).filter (·.name == symbol) <|> Worker.resolveWith read xs symbol) := by
  unfold Worker.resolveWith
  rw [Worker.locateWith]
  split
  · rename_i w found
    by_cases named : w.name = symbol <;> cases rest : Worker.locateWith read symbol xs <;>
      simp [found,named,rest,Option.filter,beq_eq_false_iff_ne]
  · rename_i bad
    cases rest : Worker.locateWith read symbol xs <;> simp [bad,rest]

end Vive.C.Scalar.Worker
