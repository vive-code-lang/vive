-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface

/-! A package's nominal declarations are stored under their source
    names, independently of the ordered procedure catalog. -/
namespace ViveProofs.Effects.Package.Catalog
open Vive.Surface Vive.Surface.Package
open Std (HashMap)

def nominal : DeclValue → Bool
  | .domain .. | .record .. | .sum .. | .resource .. => true
  | _ => false

def definitions (u : ParsedModule) := u.declarations.toList.filter fun d => nominal d.value

def TypeKeys (m : Interface) := ∀ (k : String) d, m.types[k]? = some d → d.name.text = k

def Added (m : Interface) (ds : List Decl) (out : Interface) :=
  ∀ (k : String) d, out.types[k]? = some d ↔ m.types[k]? = some d ∨ d ∈ ds ∧ d.name.text = k

theorem Added.empty (eq : m.types = out.types) : Added m [] out := by simp [Added,eq]

theorem Added.trans (h : Added a xs b) (next : Added b ys c) : Added a (xs ++ ys) c := by
  intro k d
  rw [next,h,List.mem_append,or_and_right,or_assoc]

theorem Added.keys (adds : Added m ds out) (before : TypeKeys m) : TypeKeys out := by
  intro k d found
  exact ((adds k d).mp found).elim (before k d) And.right

theorem Added.single (m : Interface) (d : Decl) (fresh : ¬m.types.contains d.name.text) :
    Added m [d] {m with types := m.types.insert d.name.text d} := by
  intro k g
  change (m.types.insert d.name.text d)[k]? = some g ↔ _
  by_cases eq : d.name.text = k
  · subst k
    have missing : m.types[d.name.text]? = none := by
      simpa [HashMap.contains_eq_isSome_getElem?] using fresh
    simp [missing,eq_comm]
    rintro rfl; rfl
  · simp [HashMap.getElem?_insert,eq]
    rintro rfl hit; contradiction

end ViveProofs.Effects.Package.Catalog
