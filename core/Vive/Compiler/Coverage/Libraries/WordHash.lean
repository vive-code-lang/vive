-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.HashMethods

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

private def anchor (name : String) (types : List Ty) (result : Value) : Value :=
  if !(types matches .word :: .word :: _) then operation "VC-007" name result
  else if name == "map_release_empty" || name.startsWith "map_into_" || name.startsWith "map_drain" then
    withField (withField result "operation" (encode name)) "section" (encode "Owning word-map resource operations")
  else
    let id := match name with
      | "map_init" | "map_drop" | "map_len" | "map_capacity"
      | "map_get" | "map_get_key_value" | "map_copy" | "map_copy_or_insert"
      | "map_try_insert" | "map_insert_if_absent" => "S-LIBRARY-032"
      | "map_remove" => "S-LIBRARY-033"
      | "map_put" => "S-LIBRARY-034"
      | "map_contains" | "map_is_empty" => "S-LIBRARY-035"
      | "map_reserve" | "map_shrink_to" | "map_shrink_to_fit" => "S-LIBRARY-036"
      | "map_clear" => "S-LIBRARY-037"
      | "map_remove_entry" => "S-LIBRARY-043"
      | _ => "VC-007"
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

def wordHash? (p : Checked) (proc : CheckedProc) (name : String) (types : List Ty) : Option Value := do
  let some method := (if name == "map_merge" then WordMap.Methods.merge? p proc types
    else hashMethods (some p) proc.decl.args name types) | none
  return anchor name types (← method? p proc (caller name proc method))

end Vive.Compiler.Coverage.Libraries
