-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Observe.Decode
import Vive.Compiler.Correspondence.Tasks.Reply

namespace Vive.Compiler.Correspondence.Tasks.Observe
open Core Reference

open Reply (Buffer Outcome width origin Copies)
open Prefix (Exit)
open Library (word)

def destinations (e : Exit) (reply : Buffer) := reply.payload.map (e.args[·]!)

/-- Slots in the parent receiving the output of the window call.
    The root and each returned slot are restored by the same call. -/
structure Observer (q : CheckedProc) (e : Exit) (reply : Buffer) (root : Nat)
    (outputs : List Nat) (bytes : List UInt64) where
  status : Nat
  here : Nat
  mark : reply.status = some status
  flag : origin (width q) e.args here = some status
  parent : origin (width q) e.args root = some 0
  values : Copies (width q) e.args reply.payload (destinations e reply)
  branch : Decoder q e.yes here root outputs bytes

def observer [DecidableEq Instr] (q : CheckedProc) (e : Exit) (buf : Buffer) (root : Nat)
    (outputs : List Nat) (bytes : List UInt64) : Result (Observer q e buf root outputs bytes) :=
  match mark : buf.status with
  | none => .error "missing task status slot"
  | some i => do
    let some slot := e.args[i]? | throw "missing caller slot for task status"
    if h : origin (width q) e.args slot = some i ∧ origin (width q) e.args root = some 0 ∧
        Copies (width q) e.args buf.payload (destinations e buf) then
      let branch ← decoder q e.yes slot root outputs bytes
      return ⟨i,slot,mark,h.1,h.2.1,h.2.2,branch⟩
    throw "task status, outputs or byte root are lost before the caller resumes"

variable {e : Exit} {buf : Buffer} {slots : Slots}

theorem Observer.restores (m : Observer q e buf root outputs bytes) (size : slots.size = width q)
    (valid : out[m.status]? = some (word code)) (parent : out[0]? = some base) :
    let restored := (e.invoke q slots banks).restore out
    restored.size = width q ∧ restored[m.here]? = some (word code) ∧ restored[root]? = some base ∧
      Reply.fields restored (destinations e buf) = Reply.fields out buf.payload := by
  let c := e.invoke q slots banks
  have live : c.parked.size = width q := by rw [Calls.Call.parked,moveArgs_size]; exact size
  obtain ⟨_,_,mark,flag,restore,values,_⟩ := m
  rw [← live] at flag restore values
  exact ⟨(restoreArgs_size _ _ _).trans live,Reply.copied flag valid,Reply.copied restore parent,values.fields⟩

theorem Observer.outcome (m : Observer q e buf root outputs bytes) (marker : slots[m.status]? = some (word code)) :
    buf.outcome true slots = if code = 0 then .values (Reply.fields slots buf.payload)
      else if code = 4 then .declined else .refused := by
  simp [Buffer.outcome,Buffer.code,Reply.classify,word,m.mark,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,marker]

end Vive.Compiler.Correspondence.Tasks.Observe
