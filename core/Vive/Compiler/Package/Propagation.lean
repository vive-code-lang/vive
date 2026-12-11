-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic

/-! Propagate native package facts between named workers. A changed
    fact schedules its dependents. Object placement uses a fixed sender
    at each materialized boundary, so an incoming change there stays local. -/
namespace Vive.Compiler.Package

structure Propagation (α : Type) where
  empty : α
  targets : String → List String
  /-- Given a target, its current value, and a contribution, return the
      updated value when the contribution adds information. -/
  extend : String → α → α → Option α
  fixed : String → Option α := fun _ => none

namespace Propagation

abbrev Table (α) := Std.HashMap String α

structure Work (α : Type) where
  table : Table α
  pending : List String

variable (flow : Propagation α)

@[inline] def read (table : Table α) (name : String) := table.getD name flow.empty

@[inline] def offered (values : String → α) (name : String) :=
  (flow.fixed name).getD (values name)

@[inline] def update (offer : α) (work : Work α) (name : String) : Work α :=
  match flow.extend name (flow.read work.table name) offer with
  | none => work
  | some next =>
    {table := work.table.insert name next,
     pending := if (flow.fixed name).isSome then work.pending else name :: work.pending}

@[inline] def send (name : String) (work : Work α) : Work α :=
  let value := flow.offered (flow.read work.table) name
  (flow.targets name).foldl (flow.update value) work

def solve (flow : Propagation α) (table : Table α) : List String → Table α
  | [] => table
  | name :: rest =>
    let work := flow.send name ⟨table,rest⟩
    solve flow work.table work.pending
partial_fixpoint

end Propagation
end Vive.Compiler.Package
