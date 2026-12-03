-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unseen
import Vive.Surface.Syntax.Declarations

/-! Find nominal references reachable from a package's exported
    declarations. A reference outside this module is a leaf. -/
namespace Vive.Surface.Package

def typeChildren : TypeRef → List String
  | .named n => [n.text] | .result a b => [a.text,b.text] | .host _ => []

def declChildren (d : Decl) : List String := match d.value with
  | .record fs => fs.toList.flatMap (fun (_,ty) => typeChildren ty)
  | .sum vs => vs.toList.flatMap (fun (_,terms) => terms.toList.flatMap typeChildren)
  | _ => []

namespace TypeGraph

open Std (HashMap HashSet)

private theorem external (types : HashMap String Decl) (seen : HashSet String)
    (miss : types[name]? = none) : Analysis.unseen types.keys (seen.insert name) = Analysis.unseen types.keys seen := by
  apply List.filter_congr
  intro k mem
  have ne : name ≠ k := by
    rintro rfl
    simp [HashMap.mem_keys,HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,miss] at mem
  simp [HashSet.contains_insert,ne]

def children (types : HashMap String Decl) (name : String) : List String :=
  match types[name]? with | some d => declChildren d | none => []

def visit (types : HashMap String Decl) (seen : HashSet String) (pending : List String) : HashSet String :=
  match pending with
  | [] => seen
  | name :: rest =>
    if seen.contains name then visit types seen rest
    else visit types (seen.insert name) (children types name ++ rest)
termination_by ((Analysis.unseen types.keys seen).length, pending.length)
decreasing_by
  · exact .right _ (by simp)
  · cases hit : types[name]? with
    | none =>
      rw [external types seen hit]
      exact .right _ (by simp [children,hit])
    | some d =>
      have key : name ∈ types.keys := by simp [HashMap.mem_keys,HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,hit]
      exact .left _ _ (Analysis.unseen_insert_lt key (by assumption))

end TypeGraph
end Vive.Surface.Package
