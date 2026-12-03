-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker

/-! Lookup of a named scalar function in emitted definition texts. -/
namespace Vive.C.Scalar.Worker

structure Definition (texts : List String) (symbol : String) where
  text : String
  worker : Worker
  member : text ∈ texts
  parsed : Parser.parseWorker text = some worker
  named : worker.name = symbol

def locate (symbol : String) : (texts : List String) → Option (Definition texts symbol)
  | [] => none
  | text :: texts => do
    match parsed : Parser.parseWorker text with
    | some w =>
      if same : w.name = symbol then return ⟨text,w,.head _,parsed,same⟩
    | none => pure ()
    let d ← locate symbol texts
    return ⟨d.text,d.worker,.tail _ d.member,d.parsed,d.named⟩

def resolve (texts : List String) (symbol : String) := (locate symbol texts).map (·.worker)

end Vive.C.Scalar.Worker
