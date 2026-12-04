-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Streams

/-! A complete tape has no empty position before a receipt.
    It is either a finite list followed by silence, or an infinite
    sequence of receipts. Each case describes one infinite run. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

def consecutive (t : Tape δ) := ∀ {i j}, i ≤ j → (t j).isSome → (t i).isSome

def entries (xs : List δ) : Tape δ := fun i => xs[i]?

def stream (f : Nat → δ) : Tape δ := fun i => some (f i)

private theorem ends {t : Tape δ} (h : consecutive t) (n : Nat) (end_ : t n = none) :
    ∃ xs, entries xs = t := by
  induction n generalizing t with
  | zero =>
    refine ⟨[],?_⟩
    funext i
    cases q : t i with
    | none => simp [entries]
    | some e =>
      have := h (Nat.zero_le i) (by simp [q])
      simp [end_] at this
  | succ n ih =>
    cases first : t 0 with
    | none =>
      refine ⟨[],?_⟩
      funext i
      cases q : t i with
      | none => simp [entries]
      | some e =>
        have := h (Nat.zero_le i) (by simp [q])
        simp [first] at this
    | some e =>
      let tail := fun i => t (i+1)
      have cont : consecutive tail := fun le => h (Nat.succ_le_succ le)
      obtain ⟨xs,eq⟩ := ih cont end_
      refine ⟨e::xs,?_⟩
      funext i; cases i
      · exact first.symm
      · exact congrFun eq _

theorem form (h : consecutive t) : (∃ xs, entries xs = t) ∨ (∃ f, stream f = t) := by
  by_cases none : ∃ i, t i = none
  · obtain ⟨i,k⟩ := none
    exact .inl (ends h i k)
  · have has (i) : (t i).isSome := by
      cases v : t i
      · exact (none ⟨i,v⟩).elim
      · rfl
    exact .inr ⟨fun i => (t i).get (has i),by funext i; simp [stream]⟩

theorem ordered (h : Uses step x tape) : consecutive tape := by
  obtain ⟨r,log⟩ := h
  exact fun le yes => log.contiguous le yes

theorem kinds : Infinite (raw step) x ↔ (∃ xs, Uses step x (entries xs)) ∨ (∃ f, Uses step x (stream f)) := by
  rw [emitted]
  constructor
  · rintro ⟨t,ok⟩
    rcases form (ordered ok) with ⟨xs,rfl⟩|⟨f,rfl⟩
    · exact .inl ⟨xs,ok⟩
    · exact .inr ⟨f,ok⟩
  · rintro (⟨xs,ok⟩|⟨f,ok⟩) <;> exact ⟨_,ok⟩

end ViveProofs.Expressions.History
