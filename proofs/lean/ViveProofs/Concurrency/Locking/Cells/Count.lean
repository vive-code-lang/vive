-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Transfer
import Vive.Core.Reference.Provider.Shared.Accounting

/-! # Held descriptors in a shared bank

    The bank spans the word-sized handle space. Its held count
    is a mathematical sum. A successful posting changes one
    cell, so its role determines the change in the count. -/
namespace ViveProofs.Concurrency.Locking.Cells
open Vive.Core Reference
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Interleaving.Hosted (Driver)
open Provider.Shared (Cell Bank Posting Role Port)

open Provider.Shared (amount amount_update takeStep)

def busy : Cell → Nat
  | .held _ => 1
  | _ => 0

noncomputable def count := amount busy

def Clear (bank : Bank) := ∀ key ty, bank key ≠ .held ty

theorem held (cell : b key = Cell.held ty) : count b ≠ 0 := by
  have eq := amount_update busy (key := key) (before := b) (cell := .closed) rfl
  have empty : Provider.Shared.install b key .closed key = .closed := by simp [Provider.Shared.install]
  rw [empty,cell] at eq
  change count b + 0 = count (Provider.Shared.install b key .closed) + 1 at eq
  omega

theorem clear_iff : Clear bank ↔ count bank = 0 := by
  constructor
  · intro open_
    apply weight.zero
    intro i _
    cases h : bank (UInt64.ofNat i) <;> first | rfl | exact (open_ _ _ h).elim
  · intro eq i ty hit
    exact held hit eq

def action : Role → Kind
  | .create | .close => .immediate
  | .acquire => .acquire
  | .release => .release

private theorem transition (ok : takeStep elem role cell v = some (post,out)) :
    Delta (some (action role)) true (busy cell) (busy post) := by
  unfold takeStep at ok
  split at ok <;> try split at ok
  all_goals first | contradiction | cases ok; rfl

theorem changed {post : Posting} (h : post.moves b c) :
    Delta (some (action post.role)) true (count b) (count c) := by
  obtain ⟨cell,took,save⟩ := h
  have eq := amount_update busy save
  have after : c post.key = cell := by simp [save,Provider.Shared.install]
  rw [after] at eq
  change count b + busy cell = count c + busy (b post.key) at eq
  have one := transition took
  cases mode : action post.role <;> simp only [mode,Delta] at one ⊢ <;> omega

end ViveProofs.Concurrency.Locking.Cells
