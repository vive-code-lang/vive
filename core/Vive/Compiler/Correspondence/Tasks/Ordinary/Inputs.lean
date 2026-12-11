-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Protocol
import Vive.Compiler.Correspondence.Tasks.Prefix.Terms

namespace Vive.Compiler.Correspondence.Tasks.Ordinary
open Core Reference

open Prefix (Knows Cell Homes Values)
open Scheduler (Activation)

/-- A readonly alias declared in the procedure's locals receives
    the same original byte descriptor as the corresponding formal. -/
def localView (row : Homes) (s : Slot) : Option Cell := do
  let .input i ← s.byteSource | none
  let .reader j ← row[i]?.join | none
  return .reader j

def enter (q : CheckedProc) (row : Homes) := row ++ q.decl.locals.toArray.map (localView row)

private theorem alias_value (known : Knows v row args) (h : localView row local_ = some x) :
    (local_.byteSource.bind (initialView args)).map Reference.Value.byteView = some (x.get v) := by
  cases init : local_.byteSource with
  | none => simp [localView,init] at h
  | some from_ =>
    cases from_ with
    | literal => simp [localView,init] at h
    | input i =>
      cases src : row[i]?.join with
      | none => simp [localView,init,src,-Option.join] at h
      | some cell =>
        cases cell <;> simp [localView,init,src,-Option.join] at h
        subst x
        simp [initialView,known.cell i _ src,Cell.get]

theorem entered (known : Knows v row args) : Knows v (enter q row) (entrySlots q args) := by
  constructor
  · simp [enter,entrySlots,known.size]
  intro i x hit
  by_cases hi : i < args.size
  · have lt : i < row.size := known.size.symm ▸ hi
    rw [enter,Array.getElem?_append_left lt] at hit
    exact Partition.entered (known.cell _ _ hit)
  · have ge : args.size ≤ i := Nat.le_of_not_gt hi
    have bound : row.size ≤ i := known.size.symm ▸ ge
    rw [enter,Array.getElem?_append_right bound,Array.getElem?_map,known.size] at hit
    rw [entrySlots,Array.getElem?_append_right ge,Array.getElem?_map]
    cases src : q.decl.locals.toArray[i-args.size]? with
    | none => simp [src] at hit
    | some s =>
      rw [src] at hit
      change localView row s = some x at hit
      exact congrArg some (alias_value known hit)

def capture (row : Homes) (arm : Parallel.Arm) := (arm.slots.map (row[·]?.join)).toArray

theorem captured (known : Knows v row slots) : Knows v (capture row arm) (Interleaving.gather slots arm) := by
  constructor
  · simp [capture,Interleaving.gather]
  intro i x hit
  rw [capture,List.getElem?_toArray,List.getElem?_map] at hit
  rw [Interleaving.gather,gatherArgs,List.getElem?_toArray,List.getElem?_map]
  cases pos : arm.slots[i]? with
  | none => simp [pos] at hit
  | some j =>
    rw [pos] at hit
    change row[j]?.join = some x at hit
    change some slots[j]! = some (some (x.get v))
    simp only [Option.map_some,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,known.cell j _ hit,Option.getD_some]

structure Worker where
  name : String
  inputs : List Cell
  formals : List String
  outputs : List String

def Worker.signature (j : Worker) : Reply.Signature := ⟨j.inputs.length,j.outputs⟩

/-- All inputs are in physical declaration order, including the
    individual fields of compound values. -/
abbrev Supplies (row : Homes) (fields : List Cell) := ∀ i : Fin fields.length, row[i.val]?.join = some fields[i.val]

abbrev Matches (j : Worker) (q : CheckedProc) (row : Homes) :=
  q.decl.name = j.name ∧ q.decl.args.map (·.name) = j.formals ++ j.outputs ∧
    j.signature.accepts q ∧ Supplies row j.inputs

def Assigned (v : Values) (j : Worker) (a : Activation) :=
  a.stack = [] ∧ a.frame.pc = 0 ∧ a.frame.proc.decl.name = j.name ∧
    a.frame.proc.decl.args.map (·.name) = j.formals ++ j.outputs ∧ j.signature.accepts a.frame.proc ∧
    ∀ i : Fin j.inputs.length, a.frame.slots[i.val]? = some (some (j.inputs[i.val].get v))

theorem assigned (ok : Matches j q row) (known : Knows v row slots) :
    Assigned v j (Partition.original q slots [] bs []) := by
  exact ⟨rfl,rfl,ok.1,ok.2.1,ok.2.2.1,fun i => Partition.entered (known.cell i.val _ (ok.2.2.2 i))⟩

def roles (v : Values) : History.Protocol Worker Unit := ⟨Worker.name,Worker.signature,fun j _ => Assigned v j⟩

end Vive.Compiler.Correspondence.Tasks.Ordinary
