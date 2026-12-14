-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Spelling
import ViveProofs.CoreSyntax.StorageOp.Scope

/-! The declaration may contain private generated slots.
    Lookup by a source word yields an ordinary or protected operand name. -/
namespace ViveProofs.CoreSyntax.StorageOp.Authored
open Vive.Core (Slot Proc)

def Labels (p : Proc) := ∀ addr ∈ p.labels, Visible addr.1

def SlotName (n : String) := OperandName n ∨ Private n

def SlotNames (slots : List Slot) := ∀ s ∈ slots, SlotName s.name

def Locals (p : Proc) := SlotNames p.locals

def Valid (p : Proc) := SlotNames p.slots

theorem SlotNames.append (a : SlotNames xs) (b : SlotNames ys) : SlotNames (xs++ys) :=
  fun x m => (List.mem_append.mp m).elim (a x) (b x)

theorem SlotNames.push (a : SlotNames xs) (named : SlotName s.name) : SlotNames (xs++[s]) := by
  apply a.append
  simpa [SlotNames] using named

theorem Valid.make (args : SlotNames p.args) (locals : Locals p) : Valid p := args.append locals

def Entries (slots ws : List String) (root : String → Prop := Header.Name) := ∀ w ∈ ws, w ∈ slots → root w

theorem Valid.entries (h : Valid p) (w : Words ws) : Entries (SystemOp.names p) ws OperandName := by
  intro k mem found
  obtain ⟨s,slot,rfl⟩ := List.mem_map.mp found
  exact (h s slot).elim id (fun p => (p.unwritten (w _ mem)).elim)

theorem Entries.indexed {root : String → Prop} (h : Entries slots ws root) (i : Index slots w n) (m : w ∈ ws := by simp) : root w := by
  obtain ⟨lt,eq,_⟩ := i
  exact h _ m (eq ▸ List.getElem_mem lt)

theorem Entries.scope (p : Proc) (h : Entries (SystemOp.names p) ws OperandName) : NamesOn (.ofProc p) ws := by
  intro w mem i idx
  exact .inl (h.indexed ((SystemOp.place_iff p).mp idx) mem)

end ViveProofs.CoreSyntax.StorageOp.Authored
