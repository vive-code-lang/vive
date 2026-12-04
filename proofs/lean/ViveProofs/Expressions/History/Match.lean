-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Streams

/-! Match one execution with one execution of the other system.
    Their silent transitions may take different numbers of steps.
    Their kth emitted receipts agree wherever they are defined. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

def Has (marks : Tape δ) (k : Nat) (e : δ) := ∃ i, count marks i = k ∧ marks i = some e

def Equal (left right : Tape δ) := ∀ i e, Has left i e ↔ Has right i e

private theorem records_same (left : Records log tape) (right : Records log' tape) : Equal log log' :=
  fun _ _ => left.receipt_iff.symm.trans right.receipt_iff

def Reproduces (left : Marked α δ) (x : α) (right : Marked β δ) (y : β) :=
  ∀ r : Run left x, ∃ s : Run right y, Equal r.marks s.marks

theorem reuse (h : ∀ t, Uses l x t → Uses r y t) : Reproduces l x r y := by
  intro a
  obtain ⟨t,from_⟩ := Progress.select_log a.marks
  obtain ⟨b,to_⟩ := h t ⟨a,from_⟩
  exact ⟨b,records_same from_ to_⟩

end ViveProofs.Expressions.History
