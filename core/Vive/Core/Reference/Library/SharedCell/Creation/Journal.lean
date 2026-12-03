-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Creation.Call
import Vive.Core.Reference.Library.SharedCell.Logged

/-! Exactly three observable creation histories. Allocation denial
    precedes every provider call. Provider refusal rolls the buffer
    back to its original value. Success moves it into a fresh cell. -/
namespace Vive.Core.Reference.Library.SharedCell.Creation

open Provider (Oracle recording)
open Provider.Shared (Bank install)
open Dialogue (Exchange emitted)
open Machine (Stop)
variable {oracle : Oracle σ} {bank : σ → Bank} {c : Certificate p q}

abbrev offered (policy : RunPolicy) (m : Memory) := (Reference.request policy m 1).1
abbrev reserved (policy : RunPolicy) (m : Memory) := (Reference.request policy m 1).2

def reject (item : Value) (m : Memory) : Effect := ⟨false,sent item,m⟩
def accept (id : UInt64) (m : Memory) : Effect := ⟨true,#[none,word id],m⟩
def event (item : Value) (out : Effect) : Exchange := ⟨.external symbol,sent item,out.ok,out.slots⟩

private inductive Response (item : Value) : Effect → Prop where
  | reject : Response item (Creation.reject item m)
  | accept {id : UInt64} : Response item (Creation.accept id m)

private theorem response {out : Effect} (shape : out.slots = reply item out) : Response item out := by
  cases out with
  | mk ok slots m =>
    cases ok
    · change slots = sent item at shape
      rw [shape]
      exact .reject
    · change slots = #[none,word (identity ⟨true,slots,m⟩)] at shape
      rw [shape]
      exact .accept

inductive Journal (oracle : Oracle σ) (bank : σ → Bank) (ty : Ty)
    (policy : RunPolicy) (m : Memory) (item : Value) (h : σ) : Stop → Memory → σ → List Exchange → Prop where
  | denied (no : offered policy m = false) :
    Journal oracle bank ty policy m item h (refused item) (reserved policy m) h []
  | refused (yes : offered policy m)
      (call : oracle (.external symbol) (sent item) (reserved policy m) h (reject item last) k)
      (same : bank k = bank h) :
    Journal oracle bank ty policy m item h (Creation.refused item) (dispose last) k [event item (reject item last)]
  | issued {id : UInt64} (yes : offered policy m)
      (call : oracle (.external symbol) (sent item) (reserved policy m) h (accept id last) k)
      (fresh : bank h id = .closed)
      (sent_ : bank k = install (bank h) id (.ready ty (full item))) :
    Journal oracle bank ty policy m item h (.returned true (handles id)) last k [event item (accept id last)]

theorem Certificate.recorded (s : ProviderLaw c oracle bank item) :
    Returned p q (recording oracle emitted) policy item m (h,[]) stop mem (k,events) ↔
      Journal oracle bank c.element policy m item h stop mem k events := by
  constructor
  · intro run
    cases yes : offered policy m
    · obtain ⟨rfl,rfl,eq⟩ := (c.denial yes).mp run
      cases eq
      exact .denied yes
    · obtain ⟨out,⟨used,tag⟩,move,rfl,rfl⟩ := (Certificate.allocated s.logging yes).mp run
      change events = [event item out] at tag
      rw [tag]
      cases response (s.respond used).1
      · exact .refused yes used move
      · exact .issued yes used move.1 move.2
  · intro journal
    cases journal with
    | denied no => exact (c.denial no).mpr ⟨rfl,rfl,rfl⟩
    | refused yes call same =>
      apply (Certificate.allocated s.logging yes).mpr
      exact ⟨_,⟨call,rfl⟩,same,rfl,rfl⟩
    | issued yes call fresh sent_ =>
      apply (Certificate.allocated s.logging yes).mpr
      exact ⟨_,⟨call,rfl⟩,⟨fresh,sent_⟩,rfl,rfl⟩

theorem Certificate.returns (s : ProviderLaw c oracle bank item) :
    Returned p q oracle policy item m h stop mem k ↔
      ∃ events, Journal oracle bank c.element policy m item h stop mem k events := by
  simp only [← Certificate.recorded s]
  constructor
  · rintro ⟨raw,ran,vis⟩
    obtain ⟨xs,rec⟩ := ran.withLog emitted []
    exact ⟨xs,raw,rec,vis⟩
  · rintro ⟨_,raw,ran,vis⟩
    exact ⟨raw,ran.forgetLog,vis⟩

end Vive.Core.Reference.Library.SharedCell.Creation
