-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Frames
import Vive.Compiler.Package.Normalized
import Vive.Compiler.Package.ABI
import Vive.Core.Check.Admission
import Vive.Core.Check.Declarations
import Vive.Core.ByteLiterals
import Vive.Core.Methods.Rows

/-! Merge dependency images, validate the shared record catalog and open its
    workers against the combined signature table. -/
namespace Vive.Compiler.Package
open Core

def mergeTargets [BEq α] [BEq β] (name : String) (old incoming : List (α × β)) :
    Result (List (α × β)) := do
  let mut targets := old
  for (key, target) in incoming do
    if let some existing := targets.lookup key then
      unless existing == target do throw s!"conflicting providers for '{name}'"
    else targets := (key, target) :: targets
  return targets

/-- Only a binding contributed by this unit is published. Repeated method
    declarations in a diamond keep one row for each selected receiver. -/
def mergeMethods (units : List Unit) : Result MethodTable := do
  let mut result := Methods.Rows.of []
  for u in units do
    for (n, row) in u.methods do
      let old := (result.lookup n).getD {hasDefault := row.hasDefault}
      unless old.hasDefault == row.hasDefault do throw s!"conflicting defaults for '{n}'"
      let targets ← mergeTargets n old.targets row.targets
      let receivers ← mergeTargets n old.receivers row.receivers
      let families ← mergeTargets n old.families row.families
      result := result.insert n {old with targets, receivers, families}
  return result.table

/-- Combine two copies of one member from separate dependency paths. -/
def Member.merge (old m : Member) : Result Member := do
  let n := m.signature.name
  unless Normalized.procedure old.signature == Normalized.procedure m.signature &&
      canonicalGrants old.abi == canonicalGrants m.abi &&
      old.withoutRefusal == m.withoutRefusal && old.requirements == m.requirements do
    throw s!"conflicting package procedure '{n}'"
  if let some a := old.body then
    if let some b := m.body then
      unless Normalized.body a == Normalized.body b do throw s!"conflicting checked definitions of '{n}'"
  if let some a := old.effects then
    if let some b := m.effects then unless a == b do throw s!"conflicting effects for '{n}'"
  return {old with body := old.body.orElse (fun _ => m.body), effects := old.effects.orElse (fun _ => m.effects)}

/-- Prebuilt libraries may carry the same dependency. Merge equal declarations
    once and keep an available body. Distinct definitions never share a name. -/
def unionBy [BEq β] (items : List α) (name : α → String) (value : α → β) : Result (List α) := do
  let mut seen : Std.HashMap String α := {}
  let mut out := #[]
  for item in items do
    let n := name item
    if let some prev := seen[n]? then
      unless value prev == value item do throw s!"conflicting package declaration '{n}'"
    else
      seen := seen.insert n item
      out := out.push item
  return out.toList

/-- Receiver spellings are published by the individual imports. Compare
    their shared declaration with the lexical spelling removed. A derived
    empty constructor adds a procedure to the provider, whose checked
    definition is compared with other copies during member merging. -/
def headerContract (h : Source.Module) : Source.Module :=
  {h with declarations := (h.declarations.filter fun d => d.emptyValue?.isNone || d.procedure.isNone).map fun d =>
    {d with procedure := d.procedure.map fun p => {p with frame.providerMethod? := none}}}

def unionHeaders (headers : List Source.Module) : Result (List Source.Module) :=
  unionBy headers (fun h => h.file.getD "") (Normalized.header ∘ headerContract)

def coalesce (units : List Unit) : Result Unit := do
  let mut members : Std.HashMap String Member := {}
  let mut order := #[]
  for m in units.flatMap (·.members) do
    let n := m.signature.name
    unless m.workerName == n do
      throw s!"package member '{n}' contains a checked body named '{m.workerName}'"
    if let some old := members[n]? then
      members := members.insert n (← old.merge m)
    else
      order := order.push n
      members := members.insert n m
  return {
    headers := ← unionHeaders (units.flatMap (·.headers))
    records := ← unionBy (units.flatMap (·.records)) (·.name) id
    slices := ← unionBy (units.flatMap (·.slices)) (·.source.name) Normalized.slice
    residents := ← unionBy (units.flatMap (·.residents)) Prod.fst id
    methods := ← mergeMethods units
    members := order.toList.map (members[·]!) }

def imported (units : List Unit) : Result Admission.Imports := do
  let entries := units.flatMap (·.members)
  let calls := SSA.signatures (entries.map (·.signature))
  return {
    members := entries.map fun m =>
      let leaf := NativeLeaf.linked ⟨m.abi, m.withoutRefusal⟩
      let q := m.body.elim (CheckedProc.ofCode {m.signature with nativeLeaf := some leaf} #[] #[] #[] calls) (·.open calls)
      ⟨m.signature,q,m.withoutRefusal⟩
    requirements := entries.flatMap fun m =>
      if m.body.isNone then m.requirements.map (Requirements.Fact.mk m.signature.name) else []
    slices := units.flatMap (·.slices)
    methods := ← mergeMethods units
    residents := units.flatMap (·.residents) }

/-- A record can refer to declarations supplied by a different image.
    Check the final catalog with the actual suppliers before installing
    any workers. Older editions may have used different declarations. -/
def linkedImports (units : List Unit) : Result Admission.Imports := do
  let records := units.flatMap (·.records)
  let _ ← Check.checkDeclarations {records,procs := []} (concreteImage := true)
  imported units

theorem linkedImports_ok (ok : linkedImports units = .ok env) : imported units = .ok env := by
  obtain ⟨_,_,done⟩ := Result.bind_ok ok
  exact done

def link (units : List Unit) : Result Checked := do
  let units := [← coalesce units]
  let lib ← linkedImports units
  return ByteLiterals.intern {
    records := units.flatMap (·.records), procs := lib.members.map (·.checked),
    methods := lib.methods, residentEdits := lib.residents}

end Vive.Compiler.Package
