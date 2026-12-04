-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Lines
import ViveProofs.CoreSyntax.Header.Clauses

/-! A worker represents its exclusive parameters by an owner
    and two bounds per child. A permit for a child names only
    that declared child. No representation slot has that identity.
    Bounds on ordinary resources retain their order and field paths. -/
namespace ViveProofs.CoreSyntax.Policy.Children
open Vive.Core
open ExclusiveSlices (physicalPermit?)
open Effects (Permit)
open Header (bind_iff)

def shifted (count : Nat) (p : Permit) := {p with slot := p.slot + count + 1}
def logical (count : Nat) (p : Permit) := p.slot < count ∧ p.fields = []

theorem omitted_iff : physicalPermit? c p = .ok none ↔ logical c p := by
  unfold physicalPermit? logical
  cases h : p.fields <;> by_cases lt : p.slot < c <;> simp [lt,pure,Except.pure,throw,bind,Except.bind]

theorem shifted_iff : physicalPermit? c p = .ok (some q) ↔ c ≤ p.slot ∧ q = shifted c p := by
  unfold physicalPermit? shifted
  by_cases lt : p.slot < c
  · cases h : p.fields <;> simp [lt,Nat.not_le_of_lt lt,pure,Except.pure,throw,bind,Except.bind]
  · simp [lt,Nat.le_of_not_gt lt,pure,Except.pure,bind,Except.bind,eq_comm]

inductive Projection (count : Nat) : List Permit → List Permit → Prop where
  | nil : Projection count [] []
  | child (valid : logical count p) (tail : Projection count ps qs) : Projection count (p::ps) qs
  | ordinary (kind : count ≤ p.slot) (tail : Projection count ps qs) : Projection count (p::ps) (shifted count p :: qs)

def project (count : Nat) := List.filterMapM (physicalPermit? count)

theorem project_iff : project c ps = .ok qs ↔ Projection c ps qs := by
  unfold project
  constructor
  · induction ps generalizing qs with
    | nil => rintro ⟨⟩; exact .nil
    | cons p ps ih =>
      rw [List.filterMapM_cons]
      intro h
      obtain ⟨v,read,h⟩ := Result.bind_ok h
      cases v with
      | none => exact .child (omitted_iff.mp read) (ih h)
      | some q =>
        obtain ⟨ord,rfl⟩ := shifted_iff.mp read
        obtain ⟨tail,ok,h⟩ := Result.bind_ok h
        cases Except.ok.inj h
        exact .ordinary ord (ih ok)
  · intro h
    induction h with
    | nil => rfl
    | child good _ ih => rw [List.filterMapM_cons,omitted_iff.mpr good]; exact ih
    | ordinary ord _ ih =>
      rw [List.filterMapM_cons,shifted_iff.mpr ⟨ord,rfl⟩]
      simp [ih,bind,Except.bind,pure,Except.pure]

theorem Projection.selected (h : Projection c ps qs) : q ∈ qs ↔ ∃ p ∈ ps, c ≤ p.slot ∧ q = shifted c p := by
  induction h with
  | nil => simp
  | child valid _ ih => simp [ih,Nat.not_le_of_lt valid.1]
  | ordinary kind _ ih => simp [ih,kind]

theorem Projection.hidden (h : Projection c ps qs) (low : q.slot < 1 + 2*c) : q ∉ qs := by
  intro bad
  obtain ⟨p,_,ord,rfl⟩ := h.selected.mp bad
  change p.slot + c + 1 < 1 + 2*c at low
  omega

theorem shifted_injective (h : shifted c p = shifted c q) : p = q := by
  cases p; cases q
  simp [shifted] at h
  simp [h]

inductive Limit (count : Nat) : Option (List Permit) → Option (List Permit) → Prop where
  | unbounded : Limit count none none
  | bounded : Projection count ps qs → Limit count (some ps) (some qs)

theorem limit_iff : Option.mapM (project c) src = .ok dst ↔ Limit c src dst := by
  constructor
  · cases src with
    | none => intro h; cases Except.ok.inj h; exact .unbounded
    | some ps =>
      intro h; obtain ⟨qs,read,h⟩ := Result.bind_ok h
      cases Except.ok.inj h
      exact .bounded (project_iff.mp read)
  · intro h; cases h with
    | unbounded => rfl
    | bounded h => simp [Option.mapM,project_iff.mpr h,bind,Except.bind,pure,Except.pure]

theorem Limit.applied (h : Limit c (some ps) dst) : ∃ qs, dst = some qs ∧ Projection c ps qs := by
  cases h with | bounded p => exact ⟨_,rfl,p⟩

end ViveProofs.CoreSyntax.Policy.Children
