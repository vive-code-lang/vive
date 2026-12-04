-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Spelling
import ViveProofs.CoreSyntax.StorageOp.Authored.Reader

/-! Name provenance for a complete array of slots, including the
    fields and private temporaries appended by the operand builder. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core (Proc Slot)

def Inventory (xs : List Slot) := ∀ s ∈ xs, Spelling s.name

def Scope (d : Proc) := Inventory d.slots

def Bindings (d : Proc) := ∀ n ∈ d.valueInputs ++ d.stagedResults, Spelling n

structure Context (d : Proc) : Prop where
  slots : Scope d
  bindings : Bindings d
  labels : Authored.Labels d

theorem Inventory.append (h : Inventory xs) (m : Inventory ys) : Inventory (xs++ys) :=
  List.forall_mem_append.mpr ⟨h,m⟩

theorem Inventory.add (h : Inventory xs) (m : Spelling s.name) : Inventory (xs ++ [s]) :=
  h.append (by simpa [Inventory] using m)

theorem Inventory.push {xs : Array Slot} (h : Inventory xs.toList) (m : Spelling s.name) : Inventory (xs.push s).toList :=
  by simpa using h.add m

theorem Inventory.collected (h : Inventory xs) : ∀ n ∈ xs.map (·.name), Spelling n := List.forall_mem_map.mpr h

theorem Inventory.same (h : Inventory xs) (eq : ys.map (·.name) = xs.map (·.name)) : Inventory ys := by
  have names := h.collected
  rw [←eq] at names
  exact List.forall_mem_map.mp names

theorem Inventory.update (h : Inventory xs) (f : Slot → Slot) (kept : ∀ s, (f s).name = s.name) (i : Nat) :
    Inventory (xs.modify i f) := by
  induction xs generalizing i with
  | nil => rw [List.modify_eq_self (by simp)]; exact h
  | cons s xs ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp h
    cases i with
    | zero => exact List.forall_mem_cons.mpr ⟨by rw [kept]; exact one,tail⟩
    | succ i => exact List.forall_mem_cons.mpr ⟨one,ih tail i⟩

theorem Inventory.suffix (h : Inventory xs) (n : Nat) : Inventory (xs.drop n) :=
  fun _ m => h _ (List.mem_of_mem_drop m)

theorem Scope.args (h : Scope d) : Inventory d.args := (List.forall_mem_append.mp h).1

theorem Scope.locals (h : Scope d) : Inventory d.locals := (List.forall_mem_append.mp h).2

theorem Scope.bindings (h : Scope d) (registered : d.valueInputs ++ d.stagedResults ⊆ d.args.map (·.name)) : Bindings d :=
  fun n mem => h.args.collected n (registered mem)

theorem Scope.names (h : Scope d) (w : Authored.Words ws) : NamesOn (.ofProc d) ws := by
  intro n m i hit
  obtain ⟨bound,e,_⟩ := (SystemOp.place_iff d).mp hit
  have spelling : Spelling n := Inventory.collected h n (e ▸ List.getElem_mem bound)
  exact spelling.place (w n m)

end ViveProofs.CoreSyntax.StorageOp.Prepared
