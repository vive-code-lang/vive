-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Borrowed.Dialogue

/-! Check the client’s ordinary success and refusal paths. The provider receives the original bias through its referenced record. The client returns the exact status and word delivered by its host, including when the host makes no callbacks or resumes after a refusing callback. -/
namespace Vive.C.Callback.Borrowed

open Core.Reference.Library
open BorrowedCallback (Kind)
open Views (Descriptor)
open Workers (Mode Path)

def params (bias : W) (out : Option W := none) : Workers.Slots W V := [.word bias,Workers.Cell.stage out]

def provided (u : TranslationUnit) (fuel : Nat) (callbacks : Host Pointer) : Workers.Host UInt64 Descriptor :=
  fun sym sig args => do
    let a ← resolve u sym
    guard (Workers.endpoint (Workers.layout u.declarations) a.worker == some sig)
    let [.word bias,result_] := args | none
    let answer ← Callback.invoke u sym callbacks (machine u fuel) bias [] result_.word?
    return ⟨answer.output.status,params answer.state answer.output.slot⟩

def run (u : TranslationUnit) (fuel : Nat) (cb : Host Pointer) (name : String) (modes : List Mode) (bias : UInt64) :=
  Workers.invoke u (provided u fuel cb) fuel name modes (params bias)

def Names.entry (n : Names) : Kind → List Mode
  | .read => n.outer
  | .weigh => [⟨.word,false⟩,result]

def leaf (name : String) (bias : W) (v : Option W) : Workers.Leaf W V :=
  ⟨name,params bias,⟨.ofBool v.isSome,params bias v⟩⟩

def answer (name : String) (bias : W) (v : Option W) : Workers.Answer W V :=
  let r := leaf name bias v
  ⟨r.returned,[r]⟩

def route (l : Port k u sym s t) (name : String) (ok : Bool) : Path :=
  let arg := Workers.Term.cell 0
  let out := if ok then some (Workers.Term.cell 1) else none
  let message := leaf s.worker arg out
  let supply := Workers.Offer.mk l.names.outer message
  ⟨name,l.names.entry k,params arg,none,some supply,message.returned⟩

structure Client (l : Port k u sym s t) (name : String) : Prop where
  callback : Handler l
  success : (route l name true).check (Workers.program u)
  refusal : (route l name false).check (Workers.program u)

instance : Decidable (Client l name) := decidable_of_iff' _
  ⟨fun h => And.intro h.callback (And.intro h.success h.refusal),fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

variable {l : Port k u sym s t} (h : Client l name) (room : Enough u n)
include h room

theorem Client.reply (m : Workers.Host UInt64 Descriptor) (out : Slot)
    (called : m s.worker l.names.outer (params bias) = some (leaf s.worker bias out).returned) :
    Workers.invoke u m n name (l.names.entry k) (params bias) = some (answer s.worker bias out) := by
  let route_ := route l name out.isSome
  let e := Workers.point ⟨none,0⟩ [bias,out.getD 0]
  have verified : route_.check (Workers.program u) := by cases out <;> first | exact h.success | exact h.refusal
  have sent : Workers.Supplies e route_.offer m := by
    intro t ht
    cases ht
    cases out <;> exact called
  have ran := route_.exec verified (by simp [Workers.Valid,route_,route]) sent room
  cases out <;> exact ran

omit h room in
theorem Port.replied (l : Port k u sym s t)
    (got : Callback.invoke u s.worker cb (machine u n) bias [] none = some ⟨events,bias,report none val⟩) :
    provided u n cb s.worker l.names.outer (params bias) = some (leaf s.worker bias val).returned := by
  simp only [provided,l.image.found,l.linked.host,guard,beq_self_eq_true,decide_true,params,Workers.Cell.stage,Workers.Cell.word?,
    Option.elim_none,Bind.bind,Option.bind]
  change (do
    let x ← Callback.invoke u s.worker cb (machine u n) bias [] none
    return Workers.Return.mk x.output.status (params x.state x.output.slot)) = _
  rw [got]
  cases val <;> rfl

theorem Client.run (script : BorrowedCallback.Script k) (cb : Host Pointer)
    (valid : Scoped bias script) (wire : cb sym [] = some (lower script).encode) :
    Borrowed.run u n cb name (l.names.entry k) bias = some (answer s.worker bias (script.journal bias).result) :=
  h.reply room _ _ (l.replied (h.callback.invoke room script cb (old := none) valid wire))

end Vive.C.Callback.Borrowed
