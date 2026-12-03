-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Calls

/-! Resolve the caller variable and the callee parameter mode before
    entering a nested C worker. An addressed actual supplies its
    object, including vacancy. Other actuals read the value or
    construct a temporary with the indicated parent and bounds. -/
namespace Vive.C.Views.Call
open Scalar (Place)

structure Route where
  slot : Nat
  writes : Bool
  window : Option Window := none
  deriving DecidableEq, Repr

def Route.pointer (r : Route) := if r.writes then some r.slot else none

private def typed (vars : Vars) (place : Place) (ty : Kind) :=
  (index? vars place).filter fun i => vars[i]?.any (·.mode.kind == ty)

def Operand.route (vars : Vars) (m : Mode) : Operand → Option Route
  | .actual arg => do
    guard (arg.pointer == m.pointer)
    return ⟨← typed vars arg.place m.kind,m.pointer,none⟩
  | .copy p => do
    guard (m == ⟨.word,true⟩)
    return ⟨← word? vars p,false,none⟩
  | .borrow ptr p => do
    guard (m == ⟨.bytes false,ptr⟩)
    return ⟨← view? vars p,false,none⟩
  | .child ptr edit w => do
    guard (m == ⟨.bytes edit,ptr⟩)
    return ⟨← view? vars w.parent edit,false,some w⟩

def Site.routes (s : Site) (vars params : Vars) : Option (List Route) := do
  guard (s.args.length = params.length)
  let bindings ← (s.args.zip params).mapM fun (arg,p) => arg.route vars p.mode
  guard ((bindings.filterMap Route.pointer).Nodup ∧ ∀ r ∈ bindings, r.writes → word32 vars r.slot = false)
  return bindings

def Site.rejected (s : Site) (get : Scalar.Lookup) :=
  s.preflight.elim (some false) fun (cond,_) => test get cond

/-- Supply the current contents of an addressed local word to a child
    borrowing it. The call plan pins that object up to its return. -/
def actual (s : Slots) (i : Nat) :=
  match s[i]? with
  | some (some (.loan (some k) _)) => (readWord s k).map (fun x => some (Value.loan (some k) x))
  | value => value

def Route.pass (vars : Vars) (s : Slots) (m : Heap) (r : Route) : Option (Option Value) :=
  match r.window with
  | none => if r.writes then actual s r.slot else (actual s r.slot).join.map some
  | some w => do
    let d ← readView s r.slot
    let offset ← value (lookup vars s) w.start
    let count ← value (lookup vars s) w.count
    return some (.view (← d.child? m offset count))

def gather (vars : Vars) (s : Slots) (m : Heap) (bindings : List Route) : Option Slots :=
  (bindings.mapM (Route.pass vars s m)).map List.toArray

def restore (caller child : Slots) (bindings : List Route) : Slots :=
  Array.ofFn fun i : Fin caller.size =>
    match bindings.zipIdx.find? (fun (r,_) => r.slot == i.val && r.writes) with
    | some (_,j) => child[j]!
    | none => caller[i]

end Vive.C.Views.Call
