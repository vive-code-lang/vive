-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Unit
import Vive.Core.Methods
import Vive.Core.Methods.Rows
import Vive.Analysis.Membership
import Vive.Surface.Driver.SelectionNames

/-! An imported method can have several providers, one per concrete tuple,
    receiver or family. Linking combines compatible providers. Publication
    keeps only the keys absent from the imports. -/
namespace Vive.Compiler.Package
open Core

/-- The lookup follows the ordered targets. A batch indexes those rows
    once and extends the index only when it adds a new key. -/
structure TargetRows (κ α : Type) [BEq κ] [Hashable κ] where
  rows : List (κ × α)
  index? : Option {m : Std.HashMap κ α // ∀ k, m[k]? = rows.lookup k}

section
variable {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]

@[inline] def TargetRows.get (r : TargetRows κ α) (k : κ) : {x // x = r.rows.lookup k} :=
  match r.index? with
  | none => ⟨r.rows.lookup k,rfl⟩
  | some m => ⟨m.val[k]?,m.property k⟩

@[inline] def TargetRows.prepend (r : TargetRows κ α) (k : κ) (v : α) : TargetRows κ α :=
  ⟨(k,v)::r.rows,r.index?.map fun m => ⟨m.val.insert k v,by
    intro j
    simp only [Std.HashMap.getElem?_insert,m.property,List.lookup_cons]
    rw [Bool.beq_comm (a := k)]
    cases j == k <;> simp⟩⟩

@[inline] def mergeTargets [BEq α] (conflict : κ → String) (old incoming : List (κ × α)) : Result (List (κ × α)) := do
  if incoming.tail.isEmpty && old.isEmpty then return incoming
  -- Scan short contributions. When a batch outgrows the default table,
  -- reserve space for the larger list before inserting its keys.
  let size := incoming.length
  let mut targets : TargetRows κ α := ⟨old, if size ≤ 12 then none else
    some ⟨Analysis.Associations.extend (.emptyWithCapacity (max size old.length)) old,
      by simp [Analysis.Associations.lookup_extend]⟩⟩
  for (key, target) in incoming do
    if let some existing := (targets.get key).val then
      unless existing == target do throw (conflict key)
    else targets := targets.prepend key target
  return targets.rows

end

def registrationConflict (file name : String) (source? : Option (String × String)) :=
  let label := Surface.Driver.SelectionNames.spell {} name
  let label := if label != name then label else
    source?.elim name fun (origin,source) => origin ++ "#" ++ source
  s!"conflicting registrations from '{file}' for '{label}'. Repack the dependencies with matching bindings."

/-- Look up the source operation and its registration owner only on a shared-key conflict. -/
def redirectConflict (units : List Unit) (name : String) (first : Option Ty) : String :=
  -- A single image can only conflict with itself, independently of its declarations.
  if units.length == 1 then s!"conflicting providers for '{name}'" else
  let p? := (units.findSome? fun u => u.members.find? (·.signature.name == name)).map (·.signature)
  let file := match Core.Methods.registrar name (p?.any fun p => p.isMethod || p.policyDefault) first with
    | .worker n => p?.elim n (·.origin)
    | .nominal n => (units.findSome? fun u => u.records.find? (·.name == n)).elim n (·.origin)
  registrationConflict file name (p?.map fun p => (p.origin,p.sourceName))

/-- Repeated declarations must agree on the default and on each shared key. -/
def mergeMethods (units : List Unit) : Result MethodTable := do
  let mut result := Methods.Rows.of []
  for u in units do
    for (n, row) in u.methods do
      let old := (result.lookup n).getD {hasDefault := row.hasDefault}
      unless old.hasDefault == row.hasDefault do throw s!"conflicting defaults for '{n}'"
      let conflict := redirectConflict units n
      let targets ← mergeTargets (fun ts => conflict ts.head?) old.targets row.targets
      let receivers ← mergeTargets (fun ty => conflict (some ty)) old.receivers row.receivers
      let families ← mergeTargets (fun key => conflict (some (.named key []))) old.families row.families
      result := result.insert n {old with targets, receivers, families}
  return result.table

@[inline] def freshTargets [BEq α] [Hashable α] [LawfulBEq α] (prior rows : List (α × β)) : List (α × β) :=
  Analysis.withMembers rows.length (prior.map Prod.fst) fun supplied =>
    rows.filter fun (key,_) => !supplied key

def freshImplementations (old : Option ProcedureBindings) (row : ProcedureBindings) : ProcedureBindings :=
  match old with
  | none => row
  | some prior =>
    {row with
      targets := freshTargets prior.targets row.targets
      receivers := freshTargets prior.receivers row.receivers
      families := freshTargets prior.families row.families}

/-- A new method can declare a default without offering any explicit targets. -/
def publishMethods (methods deps : MethodTable) : MethodTable :=
  if deps.isEmpty then methods else
  let known := Analysis.Associations.ofList deps
  methods.filterMap fun (name,row) =>
    let old := known.lookup name
    let r := freshImplementations old row
    if old.isNone || !r.targets.isEmpty || !r.receivers.isEmpty || !r.families.isEmpty then some (name,r) else none

end Vive.Compiler.Package
