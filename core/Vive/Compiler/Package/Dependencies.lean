-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Compiler.Package.Propagation

/-! A package worker inherits ABI requirements from its callees. Index
    callers once and schedule a worker only when its requirements grow. -/
namespace Vive.Compiler.Package
open Propagation

structure Dependencies (α : Type) where
  empty : α
  extend : α → α → Option α
  sparse : Bool := true

namespace Dependencies

structure Row (α : Type) where
  name : String
  calls : List String
  value : α

structure Index (α : Type) where
  callers : Table (List String) := {}
  table : Table α := {}
  pending : List String := []

variable (d : Dependencies α)

@[inline] def addCaller (name : String) (callers : Table (List String)) (callee : String) :=
  callers.alter callee fun old => some (name :: old.getD [])

@[inline] def add [BEq α] (index : Index α) (row : Row α) : Index α :=
  -- Release the previous index before either hash table grows.
  let ⟨callers,table,pending⟩ := index
  let active := row.value != d.empty
  { callers := row.calls.foldl (addCaller row.name) callers
    table := if active || !d.sparse then table.insert row.name row.value else table
    pending := if active then row.name :: pending else pending }

@[inline] def flow (callers : Table (List String)) : Propagation α :=
  { empty := d.empty, targets := (callers.getD · []), extend := fun _ => d.extend }

def solve (index : Index α) :=
  (d.flow index.callers).solve index.table index.pending

@[inline] def analyze [BEq α] (workers : List σ) (describe : σ → Row α) :=
  d.solve (workers.foldl (fun index w => d.add index (describe w)) {})

@[inline] def analyzeM [BEq α] (workers : List σ) (describe : σ → Except String (Row α)) :
    Except String (Table α) := do
  let index ← workers.foldlM (fun index w => return d.add index (← describe w)) {}
  return d.solve index

def flags : Dependencies Nat where
  empty := 0
  sparse := false
  extend prior offer :=
    let next := prior ||| offer
    if next == prior then none else some next

def names : Dependencies (List String) where
  empty := []
  extend prior offer :=
    match prior with
    | [] => if offer.isEmpty then none else some offer
    | _ :: rest =>
      let width := if rest.isEmpty then 0 else offer.length
      let extra := Analysis.withMembers width prior fun known => offer.filter (!known ·)
      if extra.isEmpty then none else some (extra ++ prior)

theorem names_extend (prior offer : List String) :
    names.extend prior offer =
      (let extra := offer.filter (!prior.contains ·)
       if extra.isEmpty then none else some (extra ++ prior)) := by
  cases prior with
  | nil =>
    have all : offer.filter (fun _ => true) = offer := List.filter_eq_self.mpr (fun _ _ => rfl)
    simp [names, all]
  | cons _ _ => rfl

end Dependencies
end Vive.Compiler.Package
