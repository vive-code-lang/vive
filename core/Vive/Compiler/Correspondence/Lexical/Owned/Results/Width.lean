-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Header

/-!
# The returned vector has the declared public width

A retained invocation ends at its own lexical return action.
That action constructs exactly the lanes of its signature. The
payload suffix therefore occupies all positions after the
parameters when the two declared widths agree.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

private theorem query_size (seen : Exact.Seeks sigs sig turn env plan replies point) (end_ : point = .returned bit out) :
    out.size = sig.width := by
  induction seen with
  | returns =>
    cases end_
    simp [Exact.Packet.values,Exact.outputs,Exact.packet,Exact.Signature.exit,Exact.Signature.projection]
  | request => cases end_
  | call _ _ ih | test _ _ ih | enter _ ih | again _ ih => exact ih end_

theorem length {p : Exact.Program} (run : Exact.Runs p supply name args prior m h bit out n k)
    (retained : (p.definition name).isSome) : out.size = (p.contracts name).width := by
  induction run with
  | external none_ _ => simp [none_] at retained
  | done here =>
    obtain ⟨_,_,seen⟩ := here
    exact query_size seen rfl
  | call _ _ _ _ ih | release _ _ ih | text _ _ _ ih | item _ _ _ ih => exact ih retained

theorem suffix (out : Slots) (ok : out.size = base+len) : readAt .slot out base len = out.toList.drop base := by
  rw [read_slots]
  apply List.ext_getElem
  · simp [ok]; omega
  · intro i h₁ _
    have inside : base+i < out.size := by
      have le : i < len := by simpa using h₁
      omega
    simp [getElem!_pos out (base+i) inside]

def Fits (head : Header rs src) (sig : Signature) :=
  sig.first = head.frame.ports.tag ∧ sig.width = head.frame.ports.tag + head.schema.width

instance : Decidable (Fits head sig) := by unfold Fits; infer_instance

theorem Certificate.width (c : Certificate p name providers) (layout : Fits c.header (p.contracts name))
    (run : Exact.Produces p supply name args m h ok out n k) :
    out.size = c.header.frame.ports.tag + c.header.schema.width :=
  (length run (p.value (by simp [c.source]))).trans layout.2

theorem Certificate.packet (c : Certificate p name providers) (layout : Fits c.header (p.contracts name))
    (input : c.inputs θ args) (supplied : Supplied p supply providers θ) (run : Exact.Produces p supply name args m h true out n k)
    (pure_ : Marked.physical c.src.types c.src.fn.result = false) (copyable : c.src.types.isResource c.src.fn.result = false)
    (ann : Lexical.Shape.read c.src.types c.src.fn.result = .ok shape) :
    ∃ ws, out.toList.drop c.header.frame.ports.tag = ws.map wrapped ∧ shape.contains ws := by
  obtain ⟨ws,eq,ok⟩ := c.words input supplied run pure_ copyable ann
  have same : c.header.schema = Schema.copy shape :=
    Except.ok.inj (c.header.result.symm.trans (Schema.read_copy pure_ copyable ann))
  have size := c.width layout run
  rw [same] at size
  rw [suffix out (len := shape.width) size] at eq
  exact ⟨ws,eq,ok⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Results
