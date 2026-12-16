-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Loan

/-! The primary resident can be a whole named place, or a field
    borrowed from an enclosing record before the first subscript. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Residents
open Core

local instance found {α : Type} [DecidableEq α] (r : Result α) (x : α) : Decidable (r = .ok x) := by
  cases r with
  | ok y => exact decidable_of_iff (y = x) (by simp)
  | error _ => exact isFalse (by simp)

abbrev PointsTo (p : Frame.Order.Program) (root : Nat) (fields : List String) (src : Nat) (path : Core.PlacePath) :=
  (src = root ∧ FieldLoan.inputPath p root fields = .ok path) ∨ FieldLoan.locate p root fields = .ok (src,path)

/-- Exclusive children are represented by their common owner in slot zero
    and one pair of bounds per authored name. -/
def openChild (dst : Nat) (window : ChildWindow) : Op :=
  .openSlice dst 0 (.reg window.first) (.reg window.count)

def childSlot (p : Frame.Order.Program) (ready : Nat) (window : ChildWindow) : Result Nat := do
  let some (.step (.openSlice dst src first count) ..) := p.read (ready - 1) | throw "missing exclusive child view"
  unless Op.openSlice dst src first count == openChild dst window do throw "different exclusive child bounds"
  return dst

inductive Origin (x : Query) (p : Frame.Order.Program) (q : CheckedProc) (first : Nat) : Nat → Prop
  | child (named : p.script.childBounds? q.decl x.receiver = some window)
      (opened : Operations.Held p q lo first dst (openChild dst window) (fun n => decide (n ≤ lo ∨ first < n))) :
      Origin x p q first dst
  | direct (named : Capture.operand p.script x.receiver = .ok (.reg src)) : Origin x p q first src
  | field (place : x.receiver.splitOn "." = key :: fields) (named : Capture.operand p.script key = .ok (.reg root))
      (start : Capture.operationAt p.script x.first = .ok entry) (layout : PointsTo p root fields src path)
      (step : Held p q entry first dst src (.member path)) : Origin x p q first dst

def origin (x : Query) (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q) (first : Nat) :
    Result {k // Origin x p q first k} :=
  match place : x.receiver.splitOn "." with
  | key::name::rest =>
    match slot : Capture.operand p.script key, start : Capture.operationAt p.script x.first with
    | .ok (.reg root),.ok entry =>
      match p.read entry with
      | some (.step (.borrow dst src path) ..) => do
        let member ← hold p q table entry first dst src (.member path)
        if resolved : PointsTo p root (name::rest) src path then return ⟨dst,.field place slot start resolved member.down⟩
        else throw "missing declared storage field"
      | _ => .error "missing initial field loan"
    | _,_ => .error "missing resident path root"
  | _ =>
    match slot : Capture.operand p.script x.receiver with
    | .ok (.reg root) => .ok ⟨root,.direct slot⟩
    | _ =>
      match named : p.script.childBounds? q.decl x.receiver with
      | none => .error "missing resident receiver"
      | some window => do
        let lo := first - 1
        let dst ← childSlot p first window
        let opened ← Operations.hold p q table lo first dst (openChild dst window) (fun n => decide (n ≤ lo ∨ first < n))
        return ⟨dst,.child named opened.down⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
