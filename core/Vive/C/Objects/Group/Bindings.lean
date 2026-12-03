-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Extents
import Vive.C.Views.Worker.Calls
import Vive.C.Objects.Locals.Execution

namespace Vive.C.Objects.Group
open Machine (Code Slots Vars index)
open Views.Call (Operand)
abbrev Invocation := Scalar.Invocation Operand

def direct (s : Scalar.Invocation) : Invocation := ⟨s.symbol,s.args.map Operand.actual,s.yes,s.no⟩

inductive Statement where
  | atom (block : Machine.Block)
  | local_ (block : Locals.Block)
  | call (site : Invocation)
  deriving DecidableEq, Repr

def lookup (c : Code) (pc : String) : Option Statement := do
  let raw ← c.worker.fetch pc
  if let some op := Locals.Parser.parse c raw then return .local_ op
  if let some b := c.fetch pc then return .atom b
  let (site,[]) ← Scalar.Parser.invocationWith Views.Call.Parser.operand raw | none
  return .call site

structure Route where
  slot : Nat
  pointer : Bool
  deriving DecidableEq, Repr

/-- Location in the original frame. A pointer to a compound
    literal refers to a distinct temporary for this invocation. -/
def parent : Operand → Scalar.Actual
  | .actual a => a
  | .copy p | .borrow _ p => ⟨p,false⟩
  | .child _ _ w => ⟨w.parent,false⟩

private def compatible (actual formal : Variable) : Operand → Bool
  | .actual arg => arg.pointer == formal.pointer && actual.ty == formal.ty &&
      (!arg.pointer || formal.constant || !actual.constant)
  | .copy _ => formal.pointer && formal.ty == "uint64_t" && actual.ty == "uint64_t"
  | .borrow pointer _ => pointer == formal.pointer && formal.ty == "vv_bytes" && actual.ty == "vv_mutbytes"
  | .child .. => false

def bindActual (vs : Vars) (arg : Operand) (formal : Variable) : Option Route := do
  let i ← index vs (parent arg).place
  guard (compatible (← vs[i]?) formal arg)
  return ⟨i,(parent arg).pointer⟩

theorem bound {vs : Vars} (h : bindActual vs a v = some r) :
    (parent a).pointer = r.pointer ∧ index vs (parent a).place = some r.slot := by
  simp [bindActual,guard,Option.bind_eq_some] at h
  obtain ⟨i,loc,_,_,_,rfl⟩ := h
  exact ⟨rfl,loc⟩

/-- The value/result convention is sound for distinct reference
    arguments. Pointees stored in descriptors share the byte heap. -/
def routes (vs formals : Vars) (site : Invocation) : Option (List Route) := do
  guard (site.args.length == formals.length)
  let rs ← (site.args.zip formals).mapM fun (a,v) => bindActual vs a v
  guard (decide (((rs.filter Route.pointer).map Route.slot).Nodup))
  return rs

def Route.pass (s : Slots) (r : Route) := if r.pointer then s[r.slot]? else s[r.slot]?.join.map some
def gather (s : Slots) (rs : List Route) := (rs.mapM (Route.pass s)).map List.toArray

/-- An updated pointed-to parameter is visible again at its
    caller's physical home on either return flag. -/
def restore (s child : Slots) (rs : List Route) : Slots :=
  Array.ofFn fun i : Fin s.size =>
    match rs.zipIdx.find? (fun (r,_) => r.slot == i.val && r.pointer) with
    | some (_,j) => child[j]!
    | none => s[i]

/-- The C literal with the source pointer and count takes the
    same descriptor value through a temporary, by value or address.
    Its parameter has no writeback route to the mutable parent. -/
theorem reborrow {vs : Vars} (h : bindActual vs (.borrow pointer p) v = some r)
    (read : Machine.get vs s p = some (.descriptor d)) :
    r.pass s = some (some (.descriptor d)) ∧ r.pointer = false := by
  obtain ⟨ptr,idx⟩ := bound h
  change false = r.pointer at ptr
  change index vs p = some r.slot at idx
  have slot : s[r.slot]?.join = some (.descriptor d) := by simpa [Machine.get,idx] using read
  exact ⟨by simp only [Route.pass,←ptr,Bool.false_eq_true,↓reduceIte,slot,Option.map_some'],ptr.symm⟩

end Vive.C.Objects.Group
