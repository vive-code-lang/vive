-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Frame
import Vive.Core.Effects.Identity

namespace Vive.Core.Reference.Provider

structure Interaction where
  label : String
  resource : Option Value
  wait : Effects.Wait
  mode : Option Value
  payload : String

/-- Observations are taken from the arguments actually passed after
    preflight. A refused allocation creates no resource. Absence of a
    declared effect is unknown and grants no purity assumption. -/
def observe (d : Proc) (types : List Ty) (c : Effects.Provider) (actual : Slots) (out : Effect) :
    Option Interaction :=
  c.slot.map fun j =>
    let resource := if c.fresh then (if out.ok then out.slots[j]! else none) else actual[j]!
    let mode := c.mode.elim (some (.word 1)) fun i => actual[i]!
    ⟨c.effect,resource,c.wait,mode,c.payload d types⟩

def names (xs : List Nat) : Effects.State :=
  (xs.map (fun i => Effects.one (.input i []))).toArray

def denote (caller : Slots) (fresh : Option Value) : Effects.Identity → Option Value
  | .input i [] => caller[i]!
  | .literal n => some (.word n.toUInt64)
  | .fresh [] => fresh
  | _ => none

def interpret (value : Effects.Identity → Option Value) (e : Effects.Event) : Interaction :=
  ⟨e.label,value e.resource,e.wait,value e.mode,e.payload⟩

private theorem named {xs : List Nat} {i j : Nat} (arg : xs[j]? = some i) :
    Effects.atPath (names xs)[j]! [] = .input i [] := by
  simp [names,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map,
    arg,Effects.one,Effects.atPath,Effects.Identity.project]
  rfl

def Whole (xs : List Nat) (ws : List CallWindow) (j : Nat) :=
  j < xs.length ∧ ∀ w ∈ ws, w.position ≠ j

private theorem read_name (prepared : prepareCall caller xs ws = .ok (some (actual,parents)))
    (whole : Whole xs ws j) :
    denote caller fresh (Effects.atPath (names xs)[j]! []) = actual[j]! := by
  have arg := getElem?_pos xs j whole.1
  have hit := (prepare_plain prepared whole.2).1
  rw [named arg,denote,CallInventory.value_eq_join actual,hit]
  simp [List.getElem?_toArray,List.getElem?_map,whole.1]

/-- Re-index the production effect projection through the caller's
    register list. Windows on other formals cannot change which handle
    acts or which blocking mode it requests. -/
theorem projected (prepared : prepareCall caller xs ws = .ok (some (actual,parents)))
    (resource : c.slot = some i) (target : Whole xs ws i)
    (mode : ∀ j ∈ c.mode, Whole xs ws j) (out : Effect) :
    let fresh := if out.ok then out.slots[i]! else none
    ((c : Effects.Provider).event d types (names xs)).map (interpret (denote caller fresh)) =
      observe d types c actual out := by
  dsimp only
  have modeEq (fresh : Option Value) :
      denote caller fresh (c.mode.elim (.literal 1) fun j => Effects.atPath (names xs)[j]! []) =
      c.mode.elim (some (.word 1)) (fun j => actual[j]!) := by
    cases m : c.mode with
    | none => rfl
    | some j => exact read_name prepared (mode j (by simp [m]))
  simp only [Effects.Provider.event,observe,resource,Option.map,interpret,modeEq]
  cases c.fresh <;> simp only [Bool.false_eq_true,↓reduceIte]
  · rw [read_name prepared target]
  · rfl

end Vive.Core.Reference.Provider
