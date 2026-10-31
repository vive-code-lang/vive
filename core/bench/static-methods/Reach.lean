-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Instantiation

open Vive.Values

def main : IO Unit := do
  let a : ProcInstance := ⟨"same",[.word]⟩
  let b : ProcInstance := ⟨"same",[.named "word" []]⟩
  let c : ProcInstance := ⟨"other",[]⟩
  let edges := fun x => if x == a then [b,b,c] else [a]
  let visited ← IO.ofExcept <| ProcInstance.reachableFromRoots [a,b,a] (fun x => .ok (edges x))
  unless visited == [a,b,c] do throw <| IO.userError "wrong visit order across a cycle"
  let failed := ProcInstance.reachableFromRoots [a,c] fun x =>
    if x == a then .ok (edges x) else .error (if x == b then "left" else "right")
  unless failed matches .error "left" do throw <| IO.userError "lost first callee error"
  IO.println "Distinct type tuples, repeated roots, cycles and ordered refusal passed."
