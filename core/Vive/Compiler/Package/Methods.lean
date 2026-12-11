-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Unit
import Vive.Core.Methods.Rows
import Vive.Analysis.Membership

/-! An imported method can have several providers, one per concrete tuple,
    receiver or family. Linking combines compatible providers. Publication
    keeps only the keys absent from the imports. -/
namespace Vive.Compiler.Package
open Core

@[inline] def foldTargets [BEq β] (name : String)
    (find : σ → α → Option β) (put : σ → α → β → σ)
    (old : σ) (incoming : List (α × β)) : Result σ := do
  let mut targets := old
  for (key, target) in incoming do
    if let some existing := find targets key then
      unless existing == target do throw s!"conflicting providers for '{name}'"
    else targets := put targets key target
  return targets

def mergeTargets {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [BEq β] (name : String)
    (old incoming : List (α × β)) : Result (List (α × β)) :=
  foldTargets name (fun table key => table.lookup key) (fun table key target => (key,target) :: table) old incoming

private abbrev TargetIndex (κ α : Type) [BEq κ] [Hashable κ] := List (κ × α) × Std.HashMap κ α

/-- A batch shares one index. An empty or singleton contribution needs
    at most one lookup in the existing rows. -/
private def indexedTargets {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [BEq β] (name : String)
    (old incoming : List (α × β)) : Result (List (α × β)) :=
  if incoming.tail.isEmpty then
    if old.isEmpty then .ok incoming else mergeTargets name old incoming
  else
    let next := foldTargets name (fun (s : TargetIndex α β) key => s.2[key]?)
      (fun s key target => ((key,target) :: s.1,s.2.insert key target))
    (next (old,Analysis.Associations.extend {} old) incoming).map Prod.fst

@[csimp] private theorem targets_eq : @mergeTargets = @indexedTargets := by
  funext α β _ _ _ _ name old incoming
  unfold indexedTargets
  split
  · rename_i short
    cases old <;> try rfl
    cases incoming with
    | nil => rfl
    | cons row tail => cases tail <;> first | rfl | contradiction
  rename_i several
  clear several
  dsimp only
  generalize hit : Analysis.Associations.extend {} old = slots
  have ok : ∀ n, slots[n]? = old.lookup n := by simp [←hit, Analysis.Associations.lookup_extend]
  clear hit
  unfold mergeTargets foldTargets
  simp only [bind_pure]
  induction incoming generalizing slots old with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨key,target⟩ := pair
    rw [List.forIn_cons,List.forIn_cons]
    simp only [ok]
    cases old.lookup key with
    | some v =>
      by_cases same : v == target
      · simp only [same,if_true,pure_bind]
        exact ih _ _ ok
      · simp only [same,Bool.false_eq_true,if_false]
        rfl
    | none =>
      simp only [pure_bind]
      apply ih
      intro n
      simp only [Std.HashMap.getElem?_insert,ok,List.lookup_cons]
      rw [Bool.beq_comm (a := key)]
      cases n == key <;> simp

/-- Repeated declarations must agree on the default and on each shared key. -/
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
