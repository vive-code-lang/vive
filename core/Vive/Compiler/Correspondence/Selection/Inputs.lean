-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex.Group
import Vive.Analysis.Unique
import Vive.Compiler.Correspondence.ProviderEquality
import Vive.Compiler.Correspondence.Selection.Instances
import Vive.Compiler.Package.Frames

/-! Restore a definition or a provider contract from the submitted
    archives before coalescing or specializing any worker. -/
namespace Vive.Compiler.Correspondence.Selection
open Core

structure Inputs where
  definition : String → Option Package.Body
  bindings : MethodTable
  records : List Record
  external : String → Option Package.Member := fun _ => none

def standalone (input : Checked) : Inputs :=
  {definition := fun n => (input.findProc? n).map Package.Body.pack,
   bindings := input.methods, records := input.records}

private def definition (m : Package.Member) : Option Package.Body :=
  m.body.filter fun body => decide (SameContract m.signature body.decl)

/-- Preserve submission order and resolve each kind of candidate on first
    use. A declaration or mismatched contract cannot hide a definition. -/
def packages (units : List Package.Unit) : Inputs :=
  letI : Hashable Record := ⟨fun r => hash r.name⟩
  let entries := Analysis.NameIndex.group (fun m : Package.Member => m.signature.name)
    (units.flatMap (·.members)) fun candidates =>
      (Thunk.mk fun _ => candidates.findSome? definition, Thunk.mk fun _ => candidates.find? (·.body.isNone))
  ⟨fun n => (entries.get n).1.get, units.flatMap (·.methods), Analysis.unique (units.flatMap (·.records)),
   fun n => (entries.get n).2.get⟩

private theorem owner {units : List Package.Unit}
    (h : m ∈ (units.flatMap (·.members)).filter (·.signature.name == name)) :
    ∃ u ∈ units, m ∈ u.members ∧ m.signature.name = name := by
  obtain ⟨members,matches_⟩ := List.mem_filter.mp h
  obtain ⟨u,unit,member⟩ := List.mem_flatMap.mp members
  exact ⟨u,unit,member,eq_of_beq matches_⟩

theorem package_member (read : (packages units).definition name = some raw) :
    ∃ u ∈ units, ∃ m ∈ u.members, m.signature.name = name ∧
      m.body = some raw ∧ SameContract m.signature raw.decl := by
  obtain ⟨m,found,h⟩ := List.exists_of_findSome?_eq_some read
  obtain ⟨u,unit,member,named⟩ := owner found
  obtain ⟨body,agrees⟩ := Option.filter_eq_some.mp h
  exact ⟨u,unit,m,member,named,body,of_decide_eq_true agrees⟩

theorem external_member (read : (packages units).external n = some m) :
    ∃ u ∈ units, m ∈ u.members ∧ m.signature.name = n ∧ m.body = none := by
  obtain ⟨u,unit,member,named⟩ := owner (List.mem_of_find?_eq_some read)
  have absent := List.find?_some read
  exact ⟨u,unit,member,named,Option.isNone_iff_eq_none.mp absent⟩

end Vive.Compiler.Correspondence.Selection
