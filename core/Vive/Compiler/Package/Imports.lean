-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Union
import Vive.Compiler.Package.Frames
import Vive.Compiler.Package.Normalized
import Vive.Compiler.Package.ABI
import Vive.Core.AdmissionInstances
import Vive.Core.Methods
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

/-- Discovery order and the first diagnostic witness can depend on the
    other roots. Each obligation still needs its complete dispatch path. -/
private def sameRequirements (a b : List Requirements.Use) :=
  let key := fun (u : Requirements.Use) => (u.goal,u.selectedBodies)
  a == b || (a.map key).isPerm (b.map key)

/-- Combine two copies of one member from separate dependency paths. -/
def Member.merge (old m : Member) : Result Member := do
  let n := m.signature.name
  unless Normalized.procedure old.signature == Normalized.procedure m.signature &&
      canonicalGrants old.abi == canonicalGrants m.abi &&
      old.withoutRefusal == m.withoutRefusal && sameRequirements old.requirements m.requirements do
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

/-- An additional binding may specialize new applications. Existing
    workers can occur both inlined and as links, so their compiled
    selections must agree with the combined table. -/
def checkChoices (methods : MethodTable) (choices : List (ProcInstance × Option ProcInstance)) :
    Result _root_.Unit := do
  let reader := (methods.index choices.length).read
  for (call,target) in choices do
    let chosen ← (reader.step call ProcedureBindings.receiverTarget?).resolve call
    unless chosen == target.getD call && AdmissionInstances.fixedChoice reader.lookup call (byReceiver := false) do
      let label := Surface.Driver.SelectionNames.spell {} call.spelling
      throw s!"conflicting compiled application '{label}'. Repack the dependencies with matching bindings."

private inductive Registration where
  | exact (types : List Ty)
  | receiver (type : Ty)
  | family (name : String)
  deriving DecidableEq, Hashable

private def Registration.first? : Registration → Option Ty
  | .exact types => types.head?
  | .receiver ty => some ty
  | .family n => some (.named n [])

open Core.Methods (Registrar)

/-- Find a key that occurs on only one side, regardless of order or repeats. -/
def differentKey? [BEq α] [Hashable α] [LawfulBEq α] (a b : List α) : Option α :=
  let missing := fun (x y : List α) =>
    Analysis.withMembers x.length y fun has => x.find? (!has ·)
  missing a b <|> missing b a

/-- Comparing positive targets alone misses a withdrawal. Attribute each
    registration as in Methods.checkOwner, independently of the target's
    origin. Two copies of an owning declaration must supply the same keys. -/
def checkRegistrations (policies : List String)
    (suppliers : List (MethodTable × List (String × String × String) × List Record)) : Result _root_.Unit := do
  let policies := Std.HashSet.ofList policies
  let mut prior : Std.HashMap Registrar (List (String × Registration)) := {}
  for (methods,workers,records) in suppliers do
    let mut issued : Std.HashMap Registrar (List (String × Registration)) := {}
    for (name,row) in methods do
      let keys := row.targets.map (Registration.exact ∘ Prod.fst) ++
        row.receivers.map (Registration.receiver ∘ Prod.fst) ++
        row.families.map (Registration.family ∘ Prod.fst)
      for key in keys do
        let owner := Core.Methods.registrar name (policies.contains name) key.first?
        issued := issued.insert owner ((name,key) :: issued.getD owner [])
    let owners := workers.map (fun (n,file,_) => (Registrar.worker n,file)) ++
      records.map (fun r => (Registrar.nominal r.name,r.origin))
    for (owner,file) in owners do
      let keys := issued.getD owner []
      if let some held := prior[owner]? then
        if held == keys then continue
        if let some (name,_) := differentKey? held keys then
          let label := Surface.Driver.SelectionNames.spell {} name
          let label := if label != name then label else
            match suppliers.findSome? fun (_,ws,_) => ws.lookup name with
            | some (origin,source) => origin ++ "#" ++ source
            | none => name
          throw s!"conflicting registrations from '{file}' for '{label}'. Repack the dependencies with matching bindings."
      prior := prior.insert owner keys

def coalesce (units : List Unit) : Result Unit := do
  let workers := units.flatMap (·.members)
  let members ← unionWith workers Member.key Member.merge
  let choices := units.flatMap (·.choices?.getD [])
  let shapes := units.flatMap (·.records)
  let headers ← unionHeaders (units.flatMap (·.headers))
  let records ← unionBy shapes (·.name) id
  return {
    choices? := if choices.isEmpty then none else some choices
    headers, records
    slices := ← unionBy (units.flatMap (·.slices)) (·.source.name) Normalized.slice
    residents := ← unionBy (units.flatMap (·.residents)) Prod.fst id
    methods := ← (do
      let methods ← mergeMethods units
      checkChoices methods choices
      if !methods.isEmpty && (workers.length != members.length || shapes.length != records.length) then
        let policies := members.filterMap fun m =>
          if m.signature.isMethod || m.signature.policyDefault then some m.signature.name else none
        -- Extra checked bodies requested for a table carry no declarations.
        let suppliers := units.filterMap fun u =>
          if u.headers.isEmpty then none else
            let workers := u.members.filterMap fun m =>
              let d := m.signature
              if d.params.isEmpty then none else some (d.name,d.origin,d.sourceName)
            some (u.methods,workers,u.records)
        checkRegistrations policies suppliers
      return methods)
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
