-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Image
import Vive.Compiler.Package.ABI
import Vive.Compiler.Load
import Vive.Core.Optimize.Inputs

namespace Vive.Compiler.Package
open Core Lean

structure Member where
  signature : Proc
  withoutRefusal : Bool
  body : Option Body
  abi : LinkedWorker
  effects : Option Loops.CallSummary
  retained : List Nat
  requirements : List Requirements.Use
  calls : List String
  mayFault : Bool
  workerSafe : Bool
  deriving ToJson, FromJson

structure Unit where
  headers : List Source.Module
  slices : List SliceInterface
  members : List Member
  methods : MethodTable
  residents : List (String × ResidentCall)
  records : List Record
  deriving ToJson, FromJson

/-- Only a binding contributed by this unit is published. Repeated method
    declarations in a diamond keep one row for each selected receiver. -/
def mergeMethods (units : List Unit) : Result MethodTable := do
  let mut result : MethodTable := []
  for u in units do
    for (n, row) in u.methods do
      let old := (result.lookup n).getD {hasDefault := row.hasDefault}
      let mut targets := old.targets
      for (ts,t) in row.targets do
        if let some existing := targets.lookup ts then
          unless existing == t do throw s!"conflicting providers for '{n}'"
        else targets := (ts,t)::targets
      result := (n,{old with targets}) :: result.filter (·.1 != n)
  return result

def imported (units : List Unit) : Result Admission.Imports := do
  let entries := units.flatMap (·.members)
  let calls := SSA.signatures (entries.map (·.signature))
  return {
    members := entries.map fun m =>
      let q := m.body.elim (CheckedProc.ofCode {m.signature with nativeLeaf := some (.linked m.abi)} #[] #[] #[] calls) (·.open calls)
      ⟨m.signature,q,m.withoutRefusal⟩
    requirements := entries.flatMap fun m =>
      if m.body.isNone then m.requirements.map (Requirements.Fact.mk m.signature.name) else []
    slices := units.flatMap (·.slices)
    methods := ← mergeMethods units
    residents := units.flatMap (·.residents) }

structure Previous where
  key : Json
  unwind : Array (List Nat)
  occupied : Array Nat
  forgets : List (Nat × Ty)
  deriving ToJson, FromJson

private def logical (k : Admission.Inputs) : Json :=
  let fields := fun (ss : List Slot) => ss.map fun s => {s with location := none}
  let decl := fun (d : Proc) => {d with
    location := "", args := fields d.args, locals := fields d.locals
    body := d.body.map fun (l : Core.Line) => {l with location := ""}
    tabulate := d.tabulate.map fun (t : TableSpec) => {t with location := ""}}
  toJson {k with
    decl := decl k.decl, body := decl k.body
    calls := k.calls.map fun (d,b) => (decl d,b)
    records := k.records.map fun (r : Record) => {r with fields := r.fields.map fun (f : Field) => {f with location := none}}}

structure Product where
  image : Unit
  cache : List (String × Previous)
  checked : List String
  reused : List String
  deriving ToJson

def admit (identity : String) (modules : List Source.Module) (dependencies : List Unit)
    (previous : List (String × Previous)) : Result Product := do
  let (source,headers) ← Frontend.packageDeclarations modules (dependencies.flatMap (·.headers))
  let deps ← imported dependencies
  let saved := Std.HashMap.ofList previous
  let memo : Admission.Memo := {package := identity, restore := fun key calls => do
    let old ← saved[key.decl.name]?
    guard (old.key == logical key)
    return {CheckedProc.ofCode key.decl key.code old.unwind old.occupied calls with implicitForgets := old.forgets}}
  (← Core.checkPackage source.program deps memo fun p requirements rows slices => show Result Product from do
    let inputs := InputPlan.analyze p
    let known := Std.HashMap.ofList <| (dependencies.flatMap (·.members)).filterMap fun m => m.effects.map (m.signature.name,·)
    let effects := Loops.EffectPlan.build p inputs (fun n k => (known[n]?).getD (Loops.CallSummary.unknown k))
    let env := environment p
    let origins := originGrants p
    let faulty ← p.callRestrictions [] false
    let unsafeWorkers ← p.callRestrictions [] true
    let members := rows.map fun row => Id.run do
      let m := row.member
      let n := m.signature.name
      -- Keep the pre-elaboration local shape for literal-call admission.
      let signature := {Admission.header m.signature with location := m.signature.location}
      let bits := env.getD n 0
      let abi := ⟨workerSymbol p.records m.checked ⟨n,[]⟩, inputs.getD n [], scalarPermissions p m.checked, faulty.names.contains n,
        bits.testBit 0, bits.testBit 1, bits.testBit 2,!unsafeWorkers.names.contains n,origins.getD n []⟩
      return {
        signature, withoutRefusal := m.withoutRefusal, body := some (Body.pack m.checked), abi,
        effects := some (effects.summary n), retained := inputs.getD n [],
        requirements := requirements.getD n [], calls := calls m.checked, mayFault := faulty.names.contains n,
        workerSafe := !unsafeWorkers.names.contains n : Member}
    let own := Std.HashSet.ofList (headers.filterMap (·.file))
    let methods := p.methods.filterMap fun (name, row) => Id.run do
      let old := deps.methods.lookup name
      let selected := row.targets.filter fun (ts,_) => (old.bind (·.targets.lookup ts)).isNone
      return if old.isNone || !selected.isEmpty then some (name,{row with targets := selected}) else none
    let residents := p.residentEdits.filter fun (n,_) => (deps.residents.lookup n).isNone
    let image := {headers, slices, members, methods, residents, records := p.records.filter (own.contains ·.origin)}
    let cache := rows.map fun row =>
      let q := row.member.checked
      (q.decl.name, (⟨logical row.inputs,q.unwind,q.occupied,q.implicitForgets⟩ : Previous))
    return {
      image, cache, checked := (rows.filter (!·.reused)).map (·.member.signature.name),
      reused := (rows.filter (·.reused)).map (·.member.signature.name)})

def link (units : List Unit) : Result Checked := do
  let lib ← imported units
  return ByteLiterals.intern {
    records := units.flatMap (·.records), procs := lib.members.map (·.checked),
    methods := lib.methods, residentEdits := lib.residents}

end Vive.Compiler.Package
