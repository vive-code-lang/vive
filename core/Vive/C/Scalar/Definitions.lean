-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker

/-! Lookup of a named scalar function in emitted definition texts. -/
namespace Vive.C.Scalar.Worker

structure DefinitionWith (read : String → Option (Worker B)) (texts : List String) (symbol : String) where
  text : String
  worker : Worker B
  member : text ∈ texts
  parsed : read text = some worker
  named : worker.name = symbol

def locateWith (read : String → Option (Worker B)) (symbol : String) :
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

end Vive.C.Scalar.Worker
