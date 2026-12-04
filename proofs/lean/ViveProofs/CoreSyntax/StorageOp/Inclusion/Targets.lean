-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Worker
import ViveProofs.CoreSyntax.Decode.Lookup
import ViveProofs.CoreSyntax.Ebnf.Instructions

/-! A source token resolved by the address table comes from a
    declared label. This supplies the target names for a control
    instruction or the continuation of a primitive. -/
namespace ViveProofs.CoreSyntax.StorageOp.Inclusion
open Vive.Core Authored
open Decode (Connected Control Label)
open Grammar (Rules Supplies)
open Ebnf (Edges Accepts)

def NamedLabels (l : Decode.Labels) := ∀ n pc, Label l n pc → Authored.Visible n

theorem indexed (h : Labels d) : NamedLabels (Decode.index d.labels) := fun _ _ hit => h _ hit.mem

theorem NamedLabels.found (h : NamedLabels l) (w : Words ws) (hit : Label l n pc) (m : n ∈ ws := by simp) :
    Header.Name n := h _ _ hit (w _ m)

def Targets (e : Check.Continuation) := e = .next ∨ Ebnf.Named true e

theorem targets (h : NamedLabels l) (w : Words e.words) (step : Connected l size pc op e ins) : Targets e := by
  obtain ⟨_,_,edge,_⟩ := step
  cases edge with
  | straight => exact .inl rfl
  | target _ dest => exact .inr ⟨rfl,h.found w dest (by simp [Check.Continuation.words])⟩
  | branch yes no =>
    exact .inr ⟨h.found w yes (by simp [Check.Continuation.words]),h.found w no (by simp [Check.Continuation.words])⟩
  | otherwise _ _ dest => exact .inr (h.found w dest (by simp [Check.Continuation.words]))
  | propagate => exact .inr trivial

theorem Targets.derives (h : Targets e) (edges : Edges g) : Accepts g (.optional (.ref "edges")) e.words := by
  rcases h with rfl | valid
  · exact .absent
  · exact .present ((Ebnf.edges_iff edges).mpr ⟨e,Call.continuation_iff.mpr rfl,valid⟩)

theorem control (g : Supplies rules Ebnf.instructions) (h : NamedLabels l) (w : Words ws)
    (read : Control (Label l) ws ins) : Accepts rules (.ref "instruction") ws := by
  apply Ebnf.control_included g (ins := ins)
  cases read with
  | ok => exact .ok
  | err => exact .err
  | fault => exact .fault
  | jump dest => exact .jump (h.found w dest)
  | branch yes no => exact .branch (h.found w yes) (h.found w no)

end ViveProofs.CoreSyntax.StorageOp.Inclusion
