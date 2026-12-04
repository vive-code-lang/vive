-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Scope

/-! Relocating instruction addresses carries their original
    source and private names through to the label table. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core

abbrev Addresses (xs : List (String × Nat)) := ∀ a ∈ xs, Authored.Visible a.1

theorem Addresses.append (a : Addresses xs) (b : Addresses ys) : Addresses (xs ++ ys) :=
  List.forall_mem_append.mpr ⟨a,b⟩

theorem Addresses.move (h : Addresses xs) (f : Nat → Nat) :
    Addresses (xs.map fun (name,i) => (name,f i)) := by
  intro p m
  obtain ⟨⟨s,n⟩,was,rfl⟩ := List.mem_map.mp m
  exact h (s,n) was

theorem Context.relabel (h : Context d) (at_ : Addresses xs) (body : Array Line) :
    Context {d with labels := xs,body} := ⟨h.slots,h.bindings,at_⟩

end ViveProofs.CoreSyntax.StorageOp.Prepared
