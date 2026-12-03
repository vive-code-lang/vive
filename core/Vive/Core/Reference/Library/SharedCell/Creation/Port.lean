-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Creation.Certificate

/-! The provider claims the staged descriptor under its fresh result
    key. Refusal retains the input, with no change in bank custody. -/
namespace Vive.Core.Reference.Library.SharedCell.Creation

open Provider (Oracle)
open Provider.Shared (Bank install Posting takeStep)

def sent (item : Value) : Slots := #[some (full item),none]
def identity (out : Effect) := match out.slots[1]! with | some (.word id) => id | _ => 0
def reply (item : Value) (out : Effect) : Slots := if out.ok then #[none,word (identity out)] else sent item

abbrev ProviderLaw (c : Certificate p q) (oracle : Oracle σ) (bank : σ → Bank) (item : Value) :=
  PortLaw c.ready.callee.decl symbol (sent item) oracle bank

def transfer (ty : Ty) (item : Value) (out : Effect) (before after : Bank) :=
  if out.ok then
    let id := identity out
    before id = .closed ∧ after = install before id (.ready ty (full item))
  else after = before

variable {out : Effect} {c : Certificate p q}

private theorem ready (pub : Dialogue.Published c.ready.callee.decl (sent item) out.ok out.slots) :
    out.slots = reply item out := by
  obtain ⟨size,values⟩ := published c.profile pub
  unfold reply
  cases ok : out.ok <;> rw [ok] at size values
  all_goals
    apply eq_slots size
    intro i bound
    change i < 2 at bound
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact values 0 (by decide)
    · first
      | exact values 1 (by decide)
      | obtain ⟨key,got⟩ := values 1 (by decide)
        change out.slots[1]! = word (identity out)
        simp [identity,got,word]

private theorem posted {id : UInt64} (moved : (Posting.mk id .create ty (some (full item)) got).moves before after) :
    before id = .closed ∧ after = install before id (.ready ty (full item)) := by
  obtain ⟨next,step,rfl⟩ := moved
  cases old : before id <;> simp [old,takeStep] at step
  obtain ⟨rfl,_⟩ := step
  exact ⟨rfl,rfl⟩

theorem ProviderLaw.respond (s : ProviderLaw c oracle bank item)
    (request : oracle (.external symbol) (sent item) m h out k) :
    out.slots = reply item out ∧ transfer c.element item out (bank h) (bank k) := by
  have slots := ready (c := c) (s.publish _ _ _ _ request)
  have send := s.send _ _ _ _ request
  refine ⟨slots,?_⟩
  unfold transfer
  by_cases ok : out.ok
  · rw [if_pos ok]
    have key : (route c.element).identity (sent item) out.slots = word (identity out) := by
      rw [slots]; simp only [reply,ok,if_true]; rfl
    exact posted (got := out.slots[0]!) (Route.transfers c.posted ok key send)
  · simpa [Provider.Shared.accepts,ok] using send

end Vive.Core.Reference.Library.SharedCell.Creation
