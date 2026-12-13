-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Datum
import ViveProofs.Renderer.Floating.Flow.Initial

/-!
# The mixed public signature supplies physical worker operands

The ordered parameter types are read from the actual worker
declaration. On an accepted tuple, every input occupies a live
slot of the required type. The sole staged output is initially
vacant. These facts provide the full argument invariant of the
typed flow simulation, including exact arity and physical layout.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Vive.IEEE (Precision Raw)
open Native.FloatingC.Export (Public Signature parameters)
open Native.FloatingC.Workers (storage)
open Vive.C.Scalar (CType Store Status put)
open Vive.C.Floating (Worker Platform carrier)
open FrameOccupancy.Composition (Shaped layout)
open Renderer.Floating.Flow (Inputs)
open Renderer.Floating (representation initial fits_carrier)

variable {n : Nat} {d : Proc} {xs : List Datum}

abbrev Modes (d : Proc) (n : Nat) := d.args.map Slot.live = List.replicate n true ++ [false]

theorem arity_eq (sig : Modes d n) : d.args.length = n+1 := by
  simpa using congrArg List.length sig

theorem length_eq (sig : Modes d n) (accept : Accepted d n xs) : xs.length = n := by
  have h := congrArg List.length accept
  simpa [parameters, arity_eq sig] using h

theorem position (sig : Modes d n) (hit : d.args[i]? = some slot) : slot.live = decide (i < n) := by
  have b := (List.getElem?_eq_some_iff.mp hit).1
  have ar := arity_eq sig
  have info := congrArg (fun ps : List Bool => ps[i]?) sig
  simp only [List.getElem?_map, hit, Option.map_some] at info
  by_cases h : i < n
  · simpa [List.getElem?_append, List.getElem?_replicate, h] using info
  · have eq : i = n := by omega
    simpa [eq] using info

theorem argument (accept : Accepted d n xs) (hit : d.args[i]? = some slot) (live : i < n) :
    ∃ x, xs[i]? = some x ∧ x.ty = slot.ty := by
  have ts := congrArg (fun ps : List Ty => ps[i]?) accept
  simp only [parameters, List.getElem?_map, List.getElem?_take, live, ↓reduceIte, hit, Option.map_some] at ts
  exact Option.map_eq_some.mp ts

theorem prepared (c : Public p name u links) (h : Accepted c.image.proc.decl c.arity xs) :
    c.image.worker.storage (actuals xs) = initial c.image.worker (slots xs) := by
  funext i
  simp only [initial, Vive.C.Scalar.Worker.storage, actuals, List.getElem?_map, slot_join]
  cases arg : xs[i]? with
  | none => rfl
  | some x =>
    have live : i < c.arity := (length_eq c.signature.modes h) ▸ (List.getElem?_eq_some_iff.mp arg).1
    have pos : i < c.image.proc.decl.args.length := by rw [arity_eq c.signature.modes]; omega
    have sig := c.image.root.view.body.shape.1
    have ptr : i < c.image.worker.params.length := (Renderer.Floating.Flow.arity sig) ▸ pos
    have slot := getElem?_pos c.image.proc.decl.args i pos
    have param := getElem?_pos c.image.worker.params i ptr
    obtain ⟨y,read,kind⟩ := argument h slot live
    cases Option.some.inj (read.symm.trans arg)
    have ty := Renderer.Floating.Flow.param_type sig param slot
    rw [←kind,x.mixedKind] at ty
    have same := (Option.some.inj ty).symm
    simp [Vive.C.Scalar.Worker.vars,List.getElem?_append,ptr,Renderer.Floating.input,same,
      Renderer.Floating.Flow.physical]

theorem supplied_modes (sig : Modes d n) (accept : Accepted d n xs) : Inputs rs d (slots xs) := by
  have len := length_eq sig accept
  have layout : Typed.Parameters rs d Slot.live (slots xs) := by
    intro i slot hit
    rw [position sig hit, CallInventory.value_eq_join, slot_join]
    by_cases live : i < n
    · obtain ⟨x, arg, kind⟩ := argument accept hit live
      simp only [live, decide_true, arg, Option.map_some, ← kind]
      exact .live x.shaped
    · rw [List.getElem?_eq_none (by omega)]
      simp only [live, decide_false, Option.map_none]
      exact .vacant
  refine ⟨layout.inputs (by simp [arity_eq sig, len, slots]),?_⟩
  intro i slot _ hit seen
  have live : slot.live := by simpa [CallInventory.value_eq_join, seen] using (layout i slot hit).present.symm
  obtain ⟨x,_,eq⟩ := argument accept hit (of_decide_eq_true ((position sig hit).symm.trans live))
  rw [←eq]
  cases x <;> trivial

theorem supplied (sig : Signature d n res) (accept : Accepted d n xs) : Inputs rs d (slots xs) :=
  supplied_modes sig.modes accept

end ViveProofs.Exports.Floating
