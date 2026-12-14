-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Instantiation.Names
import Vive.Core.Reference.Library.WordMap.Methods
import Vive.Core.Reference.Library.WordSet.Methods

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

private def anchor (name : String) (types : List Ty) (result : Value) : Value :=
  if types.take 2 != [.word,.word] then operation "VC-007" name result
  else if name == "map_release_empty" || name.startsWith "map_into_" || name.startsWith "map_drain" then
    withField (withField result "operation" (encode name)) "section" (encode "Owning word-map resource operations")
  else
    let id := match name with
      | "map_filter" | "map_filter_next" | "map_filter_close" | "map_filter_key" | "map_filter_keep" | "map_filter_take"
      | "map_iter_mut" | "map_values_mut" | "map_iter_mut_len" | "map_iter_mut_close"
      | "map_iter_mut_key" | "map_iter_mut_put" | "map_iter_mut_next"
      | "map_scan_next" | "map_iter" | "map_iter_len" | "map_iter_next"
      | "map_keys" | "map_keys_next" | "map_values" | "map_values_next"
      | "map_projection_clone" | "map_projection_len" => "VC-007"
      | "map_remove" => "S-LIBRARY-033"
      | "map_put" => "S-LIBRARY-034"
      | "map_contains" | "map_is_empty" => "S-LIBRARY-035"
      | "map_reserve" | "map_shrink_to" | "map_shrink_to_fit" => "S-LIBRARY-036"
      | "map_clear" => "S-LIBRARY-037"
      | "map_open" | "map_entry" | "map_occupied_remove" | "map_vacant_insert"
      | "map_close" | "map_vacant_close" | "map_occupied_key" | "map_vacant_key" => "VC-007"
      | "map_remove_entry" => "S-LIBRARY-043"
      | _ => if name.startsWith "set_" then "VC-007" else "S-LIBRARY-032"
    operation id name result

/-- A function returning a new table puts the reserve before the vacant owner.
    Project the initialization model into that frame before checking both exits. -/
private def caller (name : String) (q : CheckedProc) (method : Adapter.Raw.Contract) : Adapter.Raw.Contract :=
  match name, q.decl.args.head?.map (·.live) with
  | "map_init",some true => Adapter.Raw.project method.meaning
      (Adapter.Raw.packed [some 0,none] 1) WordMap.Init.spec WordMap.Init.paths
  | "set_init",some true => Adapter.Raw.project method.meaning
      ⟨[.input 1,.vacant],.original,[.output 1,.output 0],[.output 1,.vacant]⟩
      WordSet.Init.spec WordSet.Init.paths
  | _,_ => method

/-- The first callee selects a candidate. Its contract must certify
    the selected caller, including its own exits and fuel. -/
def wordHash? (p : Checked) (proc : CheckedProc) (named : InstanceNames.Rows) : Option Value := do
  let symbol ← proc.code.findSome? fun
    | .step (.call name ..) .. => some name
    | _ => none
  let worker ← (p.procedure symbol).toOption
  let instance_ ← InstanceNames.instanceOf named symbol
  let name := worker.decl.sourceName
  let some method := WordMap.Methods.get name instance_.types <|> WordSet.Methods.get name instance_.types | none
  let proof ← (caller name proc method).read? p proc
  let text := method.meaning
  let claim := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes"]
    [text.success,text.refusal,text.frame]
    [text.input,"Arbitrary allocation policy and memory. Output slots are initially vacant"]
  let cost := proof.cost
  let sized := if cost.rate == 0 then counted claim [("maxReferenceInstructions",encode cost.fixed)]
    else withField claim "referenceInstructionBound" (encode s!"{cost.fixed} + {cost.rate} × ({text.unit})")
  return anchor name instance_.types (withField sized "model" (encode text.model))

end Vive.Compiler.Coverage.Libraries
