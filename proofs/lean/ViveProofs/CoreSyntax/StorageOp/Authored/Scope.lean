-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Spelling
import ViveProofs.CoreSyntax.StorageOp.Scope

/-! The declaration may contain private generated slots.
    Lookup by a source word yields its ordinary identifier. -/
namespace ViveProofs.CoreSyntax.StorageOp.Authored
open Vive.Core (Slot Proc)

def Labels (p : Proc) := ∀ addr ∈ p.labels, Visible addr.1

def SlotNames (slots : List Slot) := ∀ s ∈ slots, Original s.name

def Locals (p : Proc) := SlotNames p.locals

def Valid (p : Proc) := SlotNames p.slots

theorem SlotNames.append (a : SlotNames xs) (b : SlotNames ys) : SlotNames (xs++ys) :=
  fun x m => (List.mem_append.mp m).elim (a x) (b x)

theorem SlotNames.push (a : SlotNames xs) (named : Original s.name) : SlotNames (xs++[s]) := by
  apply a.append
  simpa [SlotNames] using named

theorem Valid.make (args : SlotNames p.args) (locals : Locals p) : Valid p := args.append locals

def Entries (slots ws : List String) := ∀ w ∈ ws, w ∈ slots → Header.Name w

theorem Valid.entries (h : Valid p) (w : Words ws) : Entries (SystemOp.names p) ws := by
  intro k mem found
  obtain ⟨s,slot,rfl⟩ := List.mem_map.mp found
  exact (h s slot).visible (w _ mem)

theorem Entries.indexed (h : Entries slots ws) (i : Index slots w n) (m : w ∈ ws := by simp) : Header.Name w := by
  obtain ⟨lt,eq,_⟩ := i
  exact h _ m (eq ▸ List.getElem_mem lt)

theorem Entries.scope (p : Proc) (h : Entries (SystemOp.names p) ws) : NamesOn (.ofProc p) ws := by
  intro w mem i idx
  exact .inl (.inl (h.indexed ((SystemOp.place_iff p).mp idx) mem))

end ViveProofs.CoreSyntax.StorageOp.Authored
