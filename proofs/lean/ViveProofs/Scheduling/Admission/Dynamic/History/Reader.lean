-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Bits

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

/-- An admission request at a named lexical observation, with
    the vote made before applying the enclosing run policy. -/
structure Choice where
  scope : String
  name : String
  vote : Bool
  deriving DecidableEq, Repr

abbrev Record := List Choice
def votes (log : Record) := log.map Choice.vote

abbrev Offer (σ : Type) := String → String → σ → Option (Bool × σ)
abbrev Plain (σ : Type) := σ → Option (Bool × σ)

def anonymous (f : Plain σ) : Offer σ := fun _ _ => f

def byName : Offer Record := fun g n xs => match xs with
  | [] => none
  | x :: xs => if x.scope = g ∧ x.name = n then some (x.vote,xs) else none

def stream : Plain Bits := fun b => some (b 0,b.tail)

def sequence : Plain (List Bool)
  | [] => none
  | b :: xs => some (b,xs)

def Reads (f : Offer σ) (s : σ) : Record → σ → Prop
  | [],z => s = z
  | q::xs,z => ∃ m, f q.scope q.name s = some (q.vote,m) ∧ Reads f m xs z

theorem reads_append : Reads f s (xs ++ ys) z ↔ ∃ m, Reads f s xs m ∧ Reads f m ys z := by
  induction xs generalizing s with
  | nil => simp [Reads]
  | cons q xs ih =>
    constructor
    · rintro ⟨u,reply,tail⟩
      obtain ⟨m,pre,rest⟩ := ih.mp tail
      exact ⟨m,⟨u,reply,pre⟩,rest⟩
    · rintro ⟨m,⟨u,reply,pre⟩,rest⟩
      exact ⟨u,reply,ih.mpr ⟨m,pre,rest⟩⟩

private theorem exact_ {q : Choice} : byName q.scope q.name s = some (q.vote,z) ↔ s = q :: z := by
  cases s with
  | nil => simp [byName]
  | cons p ps =>
    cases p; cases q
    simp [byName,and_assoc,Choice.mk.injEq]

@[simp] theorem named_iff : Reads byName s log z ↔ s = log ++ z := by
  induction log generalizing s with
  | nil => rfl
  | cons _ _ ih => simp [Reads,exact_,ih]

@[simp] theorem stream_iff : Reads (anonymous stream) s log z ↔ s = pack (votes log) z := by
  induction log generalizing s with
  | nil => rfl
  | cons q qs ih => simp [Reads,anonymous,stream,ih,votes,unfold_pack,and_assoc]

@[simp] theorem sequence_iff : Reads (anonymous sequence) s log z ↔ s = votes log ++ z := by
  induction log generalizing s with
  | nil => rfl
  | cons q qs ih =>
    cases s <;> simp [Reads,anonymous,sequence,ih,votes]

end ViveProofs.Scheduling.Admission.Dynamic.History
