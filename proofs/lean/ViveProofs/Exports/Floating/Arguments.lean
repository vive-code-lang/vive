-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Datum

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
  have h := congrArg List.length accept.kinds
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
    ∃ x, xs[i]? = some x ∧ x.ty = payloadKind slot.ty := by
  have ts := congrArg (fun ps : List Ty => ps[i]?) accept.kinds
  simp only [parameters, List.getElem?_map, List.getElem?_take, live, ↓reduceIte, hit, Option.map_some] at ts
  exact Option.map_eq_some.mp ts

theorem parameter (c : Public p name u links) (pos : i < c.adapter.call.inputs.length) :
    ∃ (h : i < c.image.worker.params.length), c.image.worker.params[i].ty = c.adapter.call.inputs[i].ty := by
  have ptr : i < c.image.worker.params.length := by
    have count := congrArg List.length c.called.2
    simp only [List.length_map,List.length_append,List.length_singleton] at count
    omega
  have mode := congrArg (fun modes : List (CType × Bool) => modes[i]?) c.called.2
  have ix : i < (c.adapter.call.inputs.map Vive.C.Scalar.Variable.mode).length := by simpa
  simp only [List.getElem?_append_left ix,List.getElem?_map,getElem?_pos c.image.worker.params i ptr,
    getElem?_pos c.adapter.call.inputs i pos,Option.map_some,Option.some.injEq] at mode
  have same := congrArg Prod.fst (Option.some.inj mode)
  change c.image.worker.params[i].ty = c.adapter.call.inputs[i].ty at same
  exact ⟨ptr,same⟩

theorem prepared (c : Public p name u links) (h : Accepted c.image.proc.decl c.arity xs) :
    c.image.worker.storage (actuals c.adapter.call.inputs xs) = initial c.image.worker (slots xs) := by
  funext i
  simp only [initial, Vive.C.Scalar.Worker.storage, actuals, List.getElem?_zipWith, slot_join]
  cases arg : xs[i]? with
  | none => cases c.adapter.call.inputs[i]? <;> rfl
  | some x =>
    have live : i < c.arity := (length_eq c.signature.modes h) ▸ (List.getElem?_eq_some_iff.mp arg).1
    have pos : i < c.adapter.call.inputs.length := live
    obtain ⟨ptr,same⟩ := parameter c pos
    simp [Vive.C.Scalar.Worker.vars,List.getElem?_append,ptr,pos,Renderer.Floating.input,same,Datum.encoded]

theorem supplied_modes (sig : Modes d n) (accept : Accepted d n xs) : Inputs rs d (slots xs) := by
  have len := length_eq sig accept
  have layout : Typed.Parameters rs d Slot.live (slots xs) := by
    intro i slot hit
    rw [position sig hit, CallInventory.value_eq_join, slot_join]
    by_cases live : i < n
    · obtain ⟨x, arg, kind⟩ := argument accept hit live
      simp only [live, decide_true, arg, Option.map_some]
      have shape := x.shaped (rs := rs)
      rw [kind,payload_layout] at shape
      exact .live shape
    · rw [List.getElem?_eq_none (by omega)]
      simp only [live, decide_false, Option.map_none]
      exact .vacant
  refine ⟨layout.inputs (by simp [arity_eq sig, len, slots]),?_⟩
  intro i slot word hit seen
  have live : slot.live := by simpa [CallInventory.value_eq_join, seen] using (layout i slot hit).present.symm
  have pos := of_decide_eq_true ((position sig hit).symm.trans live)
  obtain ⟨x,read,_⟩ := argument accept hit pos
  have val : x.value = (Datum.word word).value := by
    have h := congrArg Option.join seen
    rw [slot_join,read] at h
    exact Option.some.inj h
  apply accept.canonical i slot.ty word
  · simp [parameters,hit,pos]
  · rwa [Datum.value_inj x (.word word) val] at read

theorem supplied (sig : Signature d n res) (accept : Accepted d n xs) : Inputs rs d (slots xs) :=
  supplied_modes sig.modes accept

end ViveProofs.Exports.Floating
