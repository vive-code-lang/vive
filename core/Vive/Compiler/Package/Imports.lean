-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Union
import Vive.Compiler.Package.Frames
import Vive.Compiler.Package.Normalized
import Vive.Compiler.Package.ABI
import Vive.Core.Check.Admission
import Vive.Core.Check.Declarations
import Vive.Core.ByteLiterals
import Vive.Compiler.Package.Methods
import Vive.Surface.Driver.SelectionNames

/-! Merge dependency images, validate the shared record catalog and open its
    workers against the combined signature table. -/
namespace Vive.Compiler.Package
open Core

private def callConflict (d : Proc) :=
  s!"conflicting checked calls of '{d.origin}::{d.sourceName}'. Use matching builds of the shared dependency."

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
  -- Opaque workers still supply the call graph used to select linked bodies.
  unless old.storage == m.storage && old.storageTypes? == m.storageTypes? && old.callTypes? == m.callTypes? &&
      old.methodSites? == m.methodSites? && old.calls == m.calls do throw (callConflict m.signature)
  if let some a := old.effects then
    if let some b := m.effects then unless a == b do throw s!"conflicting effects for '{n}'"
  return {old with body := old.body.orElse (fun _ => m.body), effects := old.effects.orElse (fun _ => m.effects)}

/-- Empty constructors are checked as members. Packed word-table readers
    call the provider. Only a saved table promise pins its width and cells. -/
def headerContract (h : Source.Module) : Source.Module :=
  {h with declarations := h.declarations.filterMap fun d =>
    if d.emptyValue?.isSome && d.procedure.isSome then none
    else match d.words, d.tableType? with
      | ["table", _, _], none => some {d with header := {d.header with content := .text d.header.words.dropLast}, body := #[]}
      | _, _ => some d}

def unionHeaders (headers : List Source.Module) : Result (List Source.Module) :=
  unionBy headers (fun h => h.file.getD "") (Normalized.header ∘ headerContract)

def Member.key (m : Member) : Result String :=
  let n := m.signature.name
  if m.workerName == n then .ok n
  else .error s!"package member '{n}' contains a checked body named '{m.workerName}'"

/-- A missing route on a shared worker means its original calls stand. -/
def mergeRoutes (units : List Unit) : Result (List (String × String × List String)) := do
  let routes ← unionBy (units.flatMap (·.routes?.getD [])) Prod.fst id
  if routes.isEmpty || units.length < 2 then return routes
  let redirected := Std.HashSet.ofList (routes.map Prod.fst)
  for u in units do
    let own := Std.HashSet.ofList ((u.routes?.getD []).map Prod.fst)
    for m in u.members do
      let n := m.signature.name
      if redirected.contains n && !own.contains n then throw (callConflict m.signature)
  return routes

/-- An additional binding may specialize new applications. Existing
    workers can occur both inlined and as links, so their compiled
    selections must agree with the combined table. -/
def checkChoices (methods : MethodTable) (choices : List (ProcInstance × Option ProcInstance)) :
    Result _root_.Unit := do
  if methods.isEmpty then return ()
  let reader := (methods.index choices.length).read
  for (call,target) in choices do
    let chosen ← (reader.choice call ProcedureBindings.receiverTarget?).resolve call
    unless chosen == target.getD call do
      let label := Surface.Driver.SelectionNames.spell {} call.spelling
      throw s!"conflicting compiled application '{label}'. Repack the dependencies with matching bindings."

def checkedMethods (units : List Unit) : Result MethodTable := do
  let methods ← mergeMethods units
  checkChoices methods (units.flatMap (·.choices?.getD []))
  return methods

theorem checkedMethods_ok (ok : checkedMethods units = .ok methods) : mergeMethods units = .ok methods := by
  obtain ⟨_,read,step⟩ := Result.bind_ok ok
  obtain ⟨_,_,done⟩ := Result.bind_ok step
  cases done
  exact read

def coalesce (units : List Unit) : Result Unit := do
  let members ← unionWith (units.flatMap (·.members)) Member.key Member.merge
  let routes ← mergeRoutes units
  let choices := units.flatMap (·.choices?.getD [])
  return {
    choices? := if choices.isEmpty then none else some choices
    routes? := if routes.isEmpty then none else some routes
    headers := ← unionHeaders (units.flatMap (·.headers))
    records := ← unionBy (units.flatMap (·.records)) (·.name) id
    slices := ← unionBy (units.flatMap (·.slices)) (·.source.name) Normalized.slice
    residents := ← unionBy (units.flatMap (·.residents)) Prod.fst id
    methods := ← checkedMethods units
    members }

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
