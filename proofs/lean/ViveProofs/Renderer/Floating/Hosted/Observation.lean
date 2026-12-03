-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Run

/-!
# Recovering the observable parameter row of a returned worker

The observer uses the declared exit mode at each formal position.
A live word or floating parameter is decoded from its typed C
carrier, and a vacant parameter has no logical payload. The
result row agrees position by position with the actual source
return frame, including signed zeros and raw NaN payloads.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference
open Native.FloatingC.Hosted (Image)
open Vive.IEEE.Ambient (Port)
open Reference.Ambient (box typeOf)
open Vive.C.Floating.Ambient (storage)
open Vive.C.Scalar (Store CType)
open Group (Carries)

def port? : Ty → Option Port
  | .word => some .word
  | .fp p => some (.fp p)
  | _ => none

def read (store : Store) (i : Nat) (ty : Ty) (live : Bool) : Option Value := do
  guard live
  let port ← port? ty
  return box port (← Vive.C.Floating.Ambient.fetch store port i)

def observed (d : Proc) (ok : Bool) (store : Store) : Slots :=
  Array.ofFn fun i : Fin d.args.length => read store i d.args[i].ty (d.liveOnExit ok d.args[i])

def visible (d : Proc) (slots : Slots) : Slots := Array.ofFn fun i : Fin d.args.length => slots[i.val]!

private theorem supported (h : Native.FloatingC.Workers.storage ty = some t) :
    ∃ port, port? ty = some port ∧ ty = typeOf port ∧ t = storage port := by
  cases ty <;> cases h <;> exact ⟨_,rfl,rfl,rfl⟩

theorem represented [Resources] (typed : Typed.Payload rs ty live (s : Slots)[i]!)
    (physical : Carries carrier s[i]? (store i)) (kind : Native.FloatingC.Workers.storage ty = some carrier) :
    read store i ty live = s[i]! := by
  obtain ⟨present,stored⟩ := typed
  cases slot : s[i]! with
  | none =>
    have no : live = false := by simpa [slot] using present.symm
    simp [read,no,guard]
  | some v =>
    have yes : live = true := by simpa [slot] using present.symm
    obtain ⟨port,valid,rfl,rfl⟩ := supported kind
    obtain ⟨x,fit,rfl⟩ := Ambient.Leaves.exists_wire (stored _ slot)
    obtain ⟨_,cell,contents⟩ := physical
    rw [CallInventory.value_eq_join] at slot
    obtain ⟨_,rfl⟩ := contents _ _ (Option.join_eq_some.mp slot) (Ambient.Leaves.representation_box fit)
    have fetched := Ambient.fetch_eq ⟨true,cell⟩ fit
    simp [read,yes,valid,fetched,guard]

theorem observation {img : Image p name sym u} (out : ReturnedAt img ok s store) :
    observed img.proc.decl ok store = visible img.proc.decl s := by
  obtain ⟨pc,ret,here⟩ := out
  have result := here.outputs ret
  unfold observed visible
  apply congrArg Array.ofFn
  funext i
  have decl := getElem?_pos img.proc.decl.args i.val i.isLt
  have lt : i.val < img.root.worker.params.length := by rw [Group.count]; exact i.isLt
  have param := getElem?_pos img.root.worker.params i.val lt
  exact represented (result _ _ decl) (Group.stored here.objects _ _ (Group.variable_at param))
    (Group.declared param decl)

end ViveProofs.Renderer.Floating.Hosted
