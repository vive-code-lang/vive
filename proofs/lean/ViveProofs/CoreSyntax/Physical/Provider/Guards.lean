-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Provider.Roles
import ViveProofs.CoreSyntax.Physical.Provider.Inputs

/-! Protocol creation needs a vacant word produced on success
    alone. Other known transitions require a live word identity.
    Only locks, sends and receives accept a live wait-mode flag. -/
namespace ViveProofs.CoreSyntax.Physical.Provider
open Vive.Core (Proc Slot Ty)
open Vive.Core.Effects (Wait)
open Vive.Frontend.Provider (checkIdentity checkFlag)

def Creates (k : Wait) := k = .newLock ∨ k = .open
def UsesFlag (k : Wait) := k = .lock ∨ k = .send ∨ k = .receive

def LiveWord (s : Slot) := s.live ∧ s.ty = .word
def Fresh (p : Proc) (s : Slot) := s.ty = .word ∧ s.live = false ∧ s.name ∈ p.yes ∧ s.name ∉ p.no

def Identity (p : Proc) (k : Wait) (s : Slot) :=
  (Creates k → Fresh p s) ∧ (¬Creates k → k ≠ .unknown → LiveWord s)

private theorem word (s : Ty) : (s == .word) ↔ s = .word := by cases s <;> simp <;> rfl

private theorem require (test : Prop) [Decidable test] (msg : String) :
    (if test then pure () else throw msg : Vive.Core.Result Unit) = .ok () ↔ test := by
  by_cases yes : test <;> simp [yes,throw,pure,Except.pure]

theorem identity_iff : checkIdentity p k s = .ok () ↔ Identity p k s := by
  unfold checkIdentity Identity Creates
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  by_cases create : k = .newLock ∨ k = .open
  · simp [create,Fresh,require,Proc.isFreshSuccessResult,Proc.liveOnExit,word,and_assoc]
  · by_cases unknown : k = .unknown <;> simp [create,unknown,LiveWord,require,word]; rfl

def Flag (k : Wait) (mode : Option Position) :=
  ∀ f, mode = some f → UsesFlag k ∧ LiveWord f.2

theorem flag_iff : checkFlag k mode = .ok () ↔ Flag k mode := by
  cases mode with
  | none => simp [checkFlag,Flag,pure,Except.pure]
  | some val =>
    cases val
    simp [checkFlag,Flag,require,UsesFlag,LiveWord,and_assoc,or_assoc,word]

end ViveProofs.CoreSyntax.Physical.Provider
