-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Run

/-!
# Recovering the observable parameter row of a returned worker

The observer uses the declared exit mode at each formal position.
A live Boolean, word or floating parameter is decoded from its typed C
carrier, and a vacant parameter has no logical payload. The
result row agrees position by position with the actual source
return frame, including signed zeros and raw NaN payloads.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference
open Native.FloatingC.Hosted (Image)
open Native.FloatingC.Flow (storage)
open Vive.C.Scalar (Store CType)
open Flow (Carries)

open Flow (physical physical_bits isWord)
open FrameOccupancy.Composition (Shaped Layout layout)

def contents (ty : Ty) (x : Int) : Value :=
  match ty with
  | .fp p => .fp p (BitVec.ofNat p.width x.toNat)
  | .octet => .octet (intWord x).toUInt8
  | .integer d => integerValue d.storage (intWord x)
  | _ => .word (intWord x)

private theorem octet_out (b : UInt8) : (intWord b.toNat).toUInt8 = b := by
  have h := intWord_nat b.toUInt64
  simpa using congrArg UInt64.toUInt8 h

private theorem restored [Resources] (kind : storage ty = some carrier)
    (shape : Shaped rs (layout rs ty) v) (enc : representation v = some n) :
    contents ty (Flow.physical carrier v n).val = v := by
  cases ty <;> try contradiction
  case fp p =>
    cases shape
    cases enc
    simp [contents,Flow.physical,isWord]
  case integer d =>
    unfold contents
    rw [physical_bits]
    change Shaped rs (Layout.integer d.storage) v at shape
    unfold Layout.integer at shape
    split at shape <;> rename_i test <;> cases shape <;> cases enc <;>
      simp [integerValue,test,octet_out,intWord_nat]
  all_goals cases shape; cases enc; simp [contents,physical_bits,octet_out,intWord_nat]

def read (store : Store) (i : Nat) (ty : Ty) (live : Bool) : Option Value := do
  guard live
  let cell ← store i
  guard (storage ty = some cell.ty)
  let n ← cell.contents
  guard (cell.ty.Fits n)
  return contents ty n

def observed (d : Proc) (ok : Bool) (store : Store) : Slots :=
  Array.ofFn fun i : Fin d.args.length => read store i d.args[i].ty (d.liveOnExit ok d.args[i])

def visible (d : Proc) (slots : Slots) : Slots := Array.ofFn fun i : Fin d.args.length => slots[i.val]!

theorem represented [Resources] (typed : Typed.Payload rs ty live (s : Slots)[i]!)
    (physical : Carries carrier s[i]? (store i)) (kind : storage ty = some carrier) :
    read store i ty live = s[i]! := by
  obtain ⟨present,stored⟩ := typed
  cases slot : s[i]! with
  | none =>
    have no : live = false := by simpa [slot] using present.symm
    simp [read,no,guard]
  | some v =>
    have yes : live = true := by simpa [slot] using present.symm
    have shape := stored _ slot
    obtain ⟨n,rep,_⟩ := Flow.encodable shape kind
    obtain ⟨_,cell,contents⟩ := physical
    rw [CallInventory.value_eq_join] at slot
    obtain ⟨car,rfl⟩ := contents _ _ (Option.join_eq_some.mp slot) rep
    have fit := Flow.physical_fits (t:=carrier) rep
    rw [←car] at fit
    simp [read,yes,cell,kind,guard]
    rw [if_pos fit]
    exact congrArg some (restored kind shape rep)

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
  exact represented (result _ _ decl) (here.parameter param)
    (Group.declared param decl)

end ViveProofs.Renderer.Floating.Hosted
