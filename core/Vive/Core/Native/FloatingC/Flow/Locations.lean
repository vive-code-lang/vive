-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Workers
import Vive.Core.Native.ScalarC.Layout

/-!
# Physical homes of mixed worker slots

A complete declaration row binds slots by position. When lowering omits
intermediates, the parameter prefix still binds by position and the
original slot numbers identify the surviving locals. A local instruction
refers to its actual C variable through this map. Each successful
lookup carries a valid logical index.
-/

namespace Vive.Core.Native.FloatingC.Flow

open Vive.C.Floating (Worker)
open Vive.C.Scalar (Variable)

abbrev Places := Nat → Option Variable

def locations (q : CheckedProc) (w : Worker) : Places :=
  if q.decl.slots.length = w.vars.length then (w.vars[·]?)
  else fun i => if i < q.decl.slots.length then ScalarC.Workers.binding w i else none

/-- Select the slot layout once per worker. In a complete frame,
    every operand and destination indexes the same declaration array. -/
def indexedLocations (q : CheckedProc) (w : Worker) : {vs : Places // vs = locations q w} :=
  let count := q.decl.slotCount
  let vars := w.vars
  if h : count = vars.length then
    let cells := vars.toArray
    ⟨(cells[·]?), by funext i; simp [locations,Proc.slots_length,count,vars,cells,h]⟩
  else
    let slots := ScalarC.Workers.indexedBinding w
    ⟨fun i => if i < count then slots.val i else none, by
      simp [locations,Proc.slots_length,count,vars,h,slots.property]⟩

def homes (vars : Places) : ScalarC.Homes :=
  ⟨fun i => (vars i).map Variable.place, fun i => (vars i).any fun v => v.ty == .i64 || v.ty == .boolean⟩

/-- A mixed call group also carries Boolean values in C boolean objects. -/
def storage : Ty → Option C.Scalar.CType
  | .boolean => some .boolean
  | ty => Workers.storage ty

/-- Local bit transfers may store the word in a signed C object. -/
def localStorage (t : Ty) : Option C.Scalar.CType :=
  if t = .integer (.structural (IntDomain.full ⟨true,.u64⟩)) then some .i64 else storage t

abbrev Signature (q : CheckedProc) (w : Worker) :=
  q.decl.args.map (storage ·.ty) = w.params.map (some ·.ty) ∧
    ∀ slot ∈ q.decl.locals, (localStorage slot.ty).isSome = true

abbrev Named (vars : Places) (op : ScalarInstr) := ∀ i ∈ op.inputs, (vars i).isSome = true

theorem within (hit : locations q w i = some v) : i < q.decl.slots.length := by
  unfold locations at hit
  split at hit
  · rw [‹q.decl.slots.length = w.vars.length›]
    exact (List.getElem?_eq_some_iff.mp hit).1
  dsimp at hit
  split at hit <;> first | assumption | contradiction

theorem parameter (sig : Signature q w) (hit : w.params[i]? = some v) : locations q w i = some v := by
  have arity := congrArg List.length sig.1
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  have bound : i < q.decl.slots.length := by simp [Proc.slots] at *; omega
  unfold locations
  split
  · change w.vars[i]? = some v
    rwa [Vive.C.Scalar.Worker.vars,List.getElem?_append_left lt]
  simp [bound,ScalarC.Workers.binding,hit]

theorem size (sig : Workers.Signature q w) : q.decl.slots.length = w.vars.length := by
  have params := congrArg List.length sig.1
  have locals := congrArg List.length sig.2
  simp only [List.length_map] at params locals
  simp [Vive.C.Scalar.Worker.vars,Proc.slots,params,locals]

theorem dense (sig : Workers.Signature q w) : locations q w = (w.vars[·]?) := by
  simp only [locations,size sig,↓reduceIte]

end Vive.Core.Native.FloatingC.Flow
