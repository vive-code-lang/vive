-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Objects
import ViveProofs.Renderer.Workers.Parameters
import Vive.Core.Reference.FrameOccupancy.Composition.Contract

/-!
# Initial C objects from the selected worker's parameter tuple

The model allocates one object at each declared position. Live word
and float arguments supply the initial representation. Locals start
without initialized integer contents. The parser's uniqueness check
makes the position address injective on declared places.

`Objects.enter` derives the complete store relation from the
validated signature and the reference call's argument contract.
-/

namespace ViveProofs.Renderer.Floating

open Vive.Core Native
open Vive.C.Scalar (Variable Cell Store)
open Vive.C.Floating (Worker)
open Native.FloatingC.Workers (Definition Signature storage layout)
open Reference.FrameOccupancy

variable {i : Nat} {w : Worker} {args : Reference.Slots}

namespace Flow

open Vive.C.Scalar (CType Number converted)
open Reference (Value)

/-- A logical word may occupy a signed, narrow or Boolean C object.
    Recode only when converting back recovers all the original bits. -/
def isWord (v : Value) := v matches .word _

def physical (ty : CType) (v : Value) (n : Number) : Number :=
  if isWord v ∧ ty ≠ n.ty ∧ intWord (ty.convert n.val) = intWord n.val
  then converted ty n.val else n

theorem physical_self (v) (n : Number) : physical n.ty v n = n := by
  simp [physical]

end Flow

def input (ty : Vive.C.Scalar.CType) (v : Reference.Value) : Option Int :=
  (representation v).map fun n => (Flow.physical ty v n).val

def initial (w : Worker) (args : Reference.Slots) : Store :=
  fun i => w.vars[i]?.map fun var =>
    ⟨var.ty,args[i]?.join.bind (input var.ty),true⟩

abbrev Indexed (w : Worker) := ∀ (i : Nat) v, w.vars[i]? = some v → w.address v.place = i

theorem indexed (defn : Definition unit symbol) : Indexed defn.worker := by
  exact fun _ _ hit => Renderer.Workers.variable_index (Vive.C.Floating.Parser.unique defn.parsed) hit

theorem Indexed.separate (idx : Indexed w) (d : Nat) : Separate (layout w) w.address d := by
  intro i x y first second apart
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some.mp first
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some.mp second
  rwa [idx d a ha, idx i b hb]

/-- Initialized numeric operands originate in the argument prefix. -/
theorem supplied (stored : (Reference.entrySlots q args)[i]? = some (some v))
    (encoded : representation v = some n) : args[i]? = some (some v) := by
  unfold Reference.entrySlots at stored
  by_cases inArgs : i < args.size
  · rwa [Array.getElem?_append_left inArgs] at stored
  rw [Array.getElem?_append_right (by omega), Array.getElem?_map] at stored
  obtain ⟨slot, _, made⟩ := Option.map_eq_some.mp stored
  have view := Reference.initial_view made
  cases v <;> contradiction

private theorem declared_param (sig : Signature q w) (param : q.decl.args[i]? = some slot) :
    ∃ v, w.vars[i]? = some v ∧ storage slot.ty = some v.ty := by
  have types := congrArg (fun xs : List (Option Vive.C.Scalar.CType) => xs[i]?) sig.1
  simp only [List.getElem?_map, param, Option.map_some] at types
  obtain ⟨x, here, kind⟩ := Option.map_eq_some.mp types.symm
  refine ⟨x, ?_, kind.symm⟩
  rw [Vive.C.Scalar.Worker.vars, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1]
  exact here

theorem carrier_type (kind : storage ty = some t) (ok : Composition.Shaped rs (Composition.layout rs ty) v)
    (encoded : representation v = some n) : t = n.ty := by
  cases ty <;> try contradiction
  all_goals cases ok; cases kind; cases encoded; rfl

theorem Objects.enter (ids : Indexed w) (sig : Signature q w) (inputs : Composition.Inputs rs q.decl args) :
    Objects w w.address (initial w args) (Reference.entrySlots q args) := by
  refine ⟨ids.separate, ?_, ?_⟩
  · intro i v hit
    refine ⟨⟨v.ty,args[i]?.join.bind (input v.ty),true⟩, ?_, rfl, rfl⟩
    rw [initial, ids i v hit, hit]; rfl
  · intro i v n held encoded
    have arg := supplied held encoded
    have lt := (Array.getElem?_eq_some_iff.mp arg).1
    rw [inputs.arity] at lt
    have here := getElem?_pos q.decl.args i lt
    have live : q.decl.args[i].live := by simpa [arg] using (inputs.present _ _ here).symm
    obtain ⟨var, decl, kind⟩ := declared_param sig here
    obtain ⟨x, found, typed⟩ := inputs.stored i _ here live
    rw [Reference.CallInventory.value_eq_join, arg] at found
    cases Option.some.inj found
    have same := carrier_type kind typed encoded
    refine ⟨var.place, ⟨var.ty, some n.val, true⟩, home decl, ?_, same, rfl⟩
    simp [initial,ids i var decl,decl,arg,input,encoded,same,Flow.physical_self]

end ViveProofs.Renderer.Floating
