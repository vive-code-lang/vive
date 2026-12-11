-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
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

/-- Preserve every candidate in submission order. A declaration or
    a mismatched contract cannot hide a later matching definition. -/
private abbrev byName (rows : List Package.Member) : Analysis.NameIndex (List Package.Member) :=
  ⟨fun name => rows.filter (·.signature.name == name)⟩

private def grouped (rows : List Package.Member) : Analysis.NameIndex (List Package.Member) :=
  let index := rows.foldr (fun m (acc : Std.HashMap String (List Package.Member)) =>
    let key := m.signature.name
    acc.insert key (m :: (acc[key]?).getD [])) (.emptyWithCapacity rows.length)
  ⟨fun n => (index[n]?).getD []⟩

@[csimp] private theorem byName_eq : byName = grouped := by
  funext rows
  unfold byName grouped
  congr 1
  funext name
  generalize rows.length = capacity
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simp only [List.foldr_cons,List.filter_cons,Std.HashMap.getElem?_insert]
    by_cases same : row.signature.name = name <;> simp [same,ih]

private def definition (m : Package.Member) : Option Package.Body :=
  m.body.filter fun body => decide (SameContract m.signature body.decl)

def packages (units : List Package.Unit) : Inputs :=
  let entries := byName (units.flatMap (·.members))
  let body := fun name => (entries.get name).findSome? definition
  let external := fun name => (entries.get name).find? (·.body.isNone)
  ⟨body,units.flatMap (·.methods),(units.flatMap (·.records)).eraseDups,external⟩

private theorem owner {units : List Package.Unit} (h : m ∈ (byName (units.flatMap (·.members))).get name) :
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
