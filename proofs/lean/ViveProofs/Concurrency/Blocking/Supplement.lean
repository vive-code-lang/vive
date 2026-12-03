-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Service

/-! # Service assumptions for unannotated provider calls

    The source may omit an interaction contract for a file or
    cursor operation. Naming that leaf gives the environment
    two obligations on an actual call. Its reply preserves the
    modeled synchronization resources, and a poll supplies a
    typed answer (a refusal also counts as an answer). -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open External (Session describe)
open Control (Contracts Handles)
open Progress (Resources)
open Fairness (Picks)
open Routing (subtree)

def listed (names : List String) (d : Proc) := d.providerEffect.isNone && names.contains d.sourceName

def immediate (d : Proc) : Effects.Provider := ⟨d.sourceName,none,.immediate,none⟩

def supplement (names : List String) : Contracts where
  effect d := if listed names d then some (immediate d) else d.providerEffect

theorem supplement.declared (h : d.providerEffect = some c) : supplement names d = some c := by
  simp [supplement,listed,h]

variable {p : Checked} {a : Activation} {r : Hosted.Request p a} {names : List String}

theorem enabled_iff : Enabled env res who r (supplement names) ↔ Enabled env res who r ∨ listed names r.callee.decl := by
  by_cases hit : listed names r.callee.decl
  · exact ⟨fun _ => .inr hit,fun _ => ⟨_,if_pos hit,.inl rfl⟩⟩
  · simp [Enabled,supplement,hit]

theorem agrees_listed {cert : Control.Certificate p name (supplement names)} (extra : listed names r.callee.decl)
    (preserve : ∀ resources, R before resources → R after resources) : Agrees cert env R who r before ans after := by
  intro state _ spec _ _ _ eq has
  have here := preserve _ has
  simp only [supplement,extra,↓reduceIte,Option.some.injEq] at eq
  subst spec
  cases ans with
  | none => exact here
  | some =>
    refine ⟨_,here,?_,rfl⟩
    intro i _ _ e
    cases e

def Replies (names : List String) (e : Session σ) (d : Hosted.Driver σ) (i : Nat) (t : Task) (w : World) (host : σ) :=
  ∀ {who a} (r : Hosted.Request e.program a), Picks i (path who) t → subtree (path who) t = some (.active a) →
    listed names r.callee.decl → ∃ out after, (describe r w).reply d host = .ok (some out,after) ∧
      e.permits (describe r w) host (some out) after

theorem responsive_iff : Responsive e d env res i t w host (supplement names) ↔
    Responsive e d env res i t w host ∧ Replies names e d i t w host := by
  constructor
  · intro avail
    exact ⟨fun r s f ok => avail r s f (enabled_iff.mpr (.inl ok)),
      fun r s f ok => avail r s f (enabled_iff.mpr (.inr ok))⟩
  · rintro ⟨default_,extra⟩ who a r s f ok
    exact (enabled_iff.mp ok).elim (default_ r s f) (extra r s f)

end ViveProofs.Concurrency.Blocking
