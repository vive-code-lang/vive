-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Union
import Vive.Compiler.Package.Frames
import Vive.Compiler.Package.Normalized
import Vive.Compiler.Package.ABI
import Vive.Core.Check.Admission
import Vive.Core.Check.Declarations
import Vive.Core.ByteLiterals
import Vive.Compiler.Package.Methods

/-! Merge dependency images, validate the shared record catalog and open its
    workers against the combined signature table. -/
namespace Vive.Compiler.Package
open Core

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

/-- Empty constructors are checked as members. Packed word-table readers
    call the provider, so their contract is independent of its cell width. -/
def headerContract (h : Source.Module) : Source.Module :=
  {h with declarations := h.declarations.filterMap fun d =>
    if d.emptyValue?.isSome && d.procedure.isSome then none
    else match d.words, d.tableType? with
      | ["table", _, _], none => some {d with header := {d.header with content := .text d.header.words.dropLast}}
      | _, _ => some d}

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

def Unit.link (unit : Unit) : Result Checked := do
  let lib ← linkedImports [unit]
  return ByteLiterals.intern {
    records := unit.records, procs := lib.members.map (·.checked),
    methods := lib.methods, residentEdits := lib.residents}

def link (units : List Unit) : Result Checked :=
  coalesce units >>= Unit.link

end Vive.Compiler.Package
