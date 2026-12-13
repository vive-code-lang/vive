-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Leaves.Rows

/-!
# Recovering the live input sequence from a typed call

The selected leaf's signature and incoming Core argument contract
determine its complete wire tuple. Each incoming word or float
has one representation and every destination is vacant. Coupling
these positions to their C objects establishes the physical
capture and writable result suffix of the handler.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Leaves

open Vive.IEEE.Ambient (Supplied Port)
open Vive.Core.Reference (Slots Value Resources)
open Vive.Core.Reference.Ambient (box)
open Vive.Core.Reference.FrameOccupancy.Composition (Inputs)
open Vive.Core.Native.FloatingC.Ambient (Leaf)
open Vive.C.Floating.Ambient (Handler storage)
open Vive.C.Scalar (Store)
open Flow (Carries)

private def Present (s : Nat → Option (Option Value)) (ps : List Port) :=
  ∀ (i : Nat) p, ps[i]? = some p → ∃ w, w.toNat < 2^p.width ∧ s i = some (some (box p w))

private theorem extract {get : Nat → Option (Option Value)} {ps : List Port} (h : Present get ps) :
    ∃ ws, Supplied ps ws ∧ ∀ (i : Nat) p w, ps[i]? = some p → ws[i]? = some w → get i = some (some (box p w)) := by
  induction ps generalizing get with
  | nil => exact ⟨[],True.intro,by simp⟩
  | cons k ks ih =>
    obtain ⟨x,hi,first⟩ := h 0 k rfl
    obtain ⟨xs,valid,rest⟩ := ih (get := fun i => get (i+1)) (fun i p port => h (i+1) p port)
    refine ⟨x::xs,⟨hi,valid⟩,?_⟩
    intro i p w port wire
    cases i with
    | zero => cases Option.some.inj port; cases Option.some.inj wire; exact first
    | succ j => exact rest j p w port wire

variable (c : Leaf p ts name sym)

theorem input_port {i : Nat} (h : c.handler.inputs[i]? = some port) :
    ∃ s, Role c.proc.decl i port true s := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  have pp : (ports c.handler)[i]? = some port := by rw [List.getElem?_append_left hi]; exact h
  simpa [hi] using at_port c pp

theorem output_port {j : Nat} (h : c.handler.outputs[j]? = some port) :
    ∃ s, Role c.proc.decl (c.handler.inputs.length+j) port false s := by
  let i := c.handler.inputs.length
  have pp : (ports c.handler)[i+j]? = some port := by
    rw [List.getElem?_append_right (by omega),show i+j-c.handler.inputs.length=j by omega]; exact h
  simpa [show ¬ i+j < c.handler.inputs.length by omega] using at_port c pp

private theorem present [Resources] (entry : Vive.Core.Reference.FrameOccupancy.Composition.Inputs rs c.proc.decl args) :
    Present (fun i => args[i]?) c.handler.inputs := by
  intro i port found
  obtain ⟨s,h⟩ := input_port c found
  obtain ⟨v,live,kind⟩ := entry.stored _ _ h.declared h.entry
  rw [h.kind] at kind
  obtain ⟨w,fit,rfl⟩ := exists_wire kind
  refine ⟨w,fit,?_⟩
  rw [Vive.Core.Reference.CallInventory.value_eq_join] at live
  exact Option.join_eq_some.mp live

theorem absent [Resources] (entry : Vive.Core.Reference.FrameOccupancy.Composition.Inputs rs c.proc.decl args) (k : Nat) (hi : k < c.handler.outputs.length) :
    args[c.handler.inputs.length+k]? = some none := by
  obtain ⟨s,h⟩ := output_port c (getElem?_pos c.handler.outputs k hi)
  have no := entry.present _ s h.declared
  have lo := (List.getElem?_eq_some_iff.mp h.declared).1
  rw [← entry.arity] at lo
  rw [h.entry,getElem?_pos args _ lo] at no
  rw [getElem?_pos args _ lo]
  simp at no
  rw [no]

theorem initial_frame [Resources] (entry : Vive.Core.Reference.FrameOccupancy.Composition.Inputs rs c.proc.decl args) :
    ∃ xs, Supplied c.handler.inputs xs ∧ args = initial c.handler xs := by
  obtain ⟨xs,fit,read⟩ := extract (present c entry)
  have size := entry.arity.trans (length c)
  have rep := slots_size fit (ws := none) (fun _ bad => by contradiction)
  refine ⟨xs,fit,?_⟩
  change args = slots c.handler xs none
  apply Array.ext (size.trans rep.symm)
  intro j hj hj'
  have eq : args[j]? = (slots c.handler xs none)[j]? := by
    by_cases lt : j < c.handler.inputs.length
    · have pp := getElem?_pos c.handler.inputs j lt
      obtain ⟨_,val,_⟩ := supply_at fit pp
      exact (read _ _ _ pp val).trans (input_at fit pp val).symm
    · let k := j-c.handler.inputs.length
      have count_ : k < c.handler.outputs.length := by simp only [ports,List.length_append] at size; dsimp [k]; omega
      have n : c.handler.inputs.length+k = j := by dsimp [k]; omega
      rw [← n,absent c entry k count_,vacant_at fit count_]
  simpa only [getElem?_pos args j hj,getElem?_pos (slots c.handler xs none) j hj',Option.some.injEq] using eq

def Aligned (h : Handler) (args : Slots) (store : Store) :=
  ∀ (i : Nat) p, (ports h)[i]? = some p → Carries (storage p) args[i]? (store i)

theorem ready [Resources] (entry : Vive.Core.Reference.FrameOccupancy.Composition.Inputs rs c.proc.decl args) (align : Aligned c.handler args store) :
    ∃ xs, Ready c.handler args store xs := by
  obtain ⟨xs,fit,frame⟩ := initial_frame c entry
  refine ⟨xs,fit,frame,capture_eq fit ?_,?_⟩
  · intro j p v pp vv
    have lt := (List.getElem?_eq_some_iff.mp pp).1
    have role : (ports c.handler)[j]? = some p := by rw [List.getElem?_append_left lt]; exact pp
    obtain ⟨_,cell,contents⟩ := align j p role
    have val : args[j]? = some (some (box p v)) := by rw [frame]; exact input_at (res := none) fit pp vv
    obtain ⟨_,other,bound⟩ := supply_at fit pp
    cases Option.some.inj (other.symm.trans vv)
    obtain ⟨_,rfl⟩ := contents _ _ val (representation_box bound)
    rw [Nat.zero_add]
    exact ⟨true,by simpa [Flow.physical] using cell⟩
  · intro j p pp
    have role : (ports c.handler)[c.handler.inputs.length+j]? = some p := by
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact pp
    obtain ⟨_,cell,_⟩ := align _ p role
    exact ⟨_,cell⟩

end ViveProofs.Renderer.Floating.Ambient.Leaves
