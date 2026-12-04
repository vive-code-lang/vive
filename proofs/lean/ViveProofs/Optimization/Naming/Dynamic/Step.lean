-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Cache

/-! Producer transitions preserve the interpretation of all SSA names in a shared environment. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
def initial (cfg : CFG) (tag : Value → α) (i : Nat) := tag (if cfg.entry[i]! then .input i else .vacant)

structure Advances (cfg : CFG) (tag : Value → α) (pc : Nat) (side : Exit) (old new_ : Store α) : Prop where
  put : ∀ i v, (i,.value v) ∈ changes cfg.effects[pc]! side → new_ i = tag v
  copy : ∀ i j, (i,.copy j) ∈ changes cfg.effects[pc]! side → new_ i = old j
  keep : ∀ i, (i < cfg.entry.size → Keeps i (changes cfg.effects[pc]! side)) → new_ i = old i

inductive Gives (cfg : CFG) (tag : Value → α) (history : Cache α) : Edge → Store α → Prop where
  | start : Gives cfg tag history .entry (initial cfg tag)
  | transfer (hit : history pc = some s) (sends : Advances cfg tag pc side s t) : Gives cfg tag history (.from pc side) t

theorem Gives.declares {path : Routes cfg} {r : Ranked path} (agrees : Agrees r value history)
    (h : Gives cfg value history e f) : Declares path value history (.exit e) f := by
  intro i key src
  generalize eq : Point.exit e = pos at src
  induction src <;> try contradiction
  case entry =>
    cases eq; cases h
    simp only [initial]
    split <;> rfl
  case store write =>
    cases eq
    cases h with | transfer _ update =>
      rw [ground (r.ordinary write),update.put _ _ write]
  case copy hit src _ =>
    cases eq
    cases h with | transfer at_ update =>
      rw [update.copy _ _ hit]
      exact (agrees at_).2 src
  case keep hold src _ =>
    cases eq
    cases h with | transfer at_ update =>
      rw [update.keep _ hold]
      exact (agrees at_).2 src
  case redirect _ final first _ => exact agrees.redirect (first eq) final

theorem fixed_at {path : Routes cfg} {r : Ranked path} (h : Agrees r tag old) (has : old pc = some s) :
    Fixed cfg tag s := by
  intro i mark
  exact Option.some.inj ((h has).2 (.fixed mark)).symm

theorem Gives.fixed {path : Routes cfg} {r : Ranked path} (h : Agrees r tag old) (valid : Indexed cfg) (sends : Gives cfg tag old e f) :
    Fixed cfg tag f := by
  intro i mark
  obtain ⟨here,same⟩ := unchanged valid mark
  cases sends with
  | start => simp [initial,here]
  | transfer hit updates => exact (updates.keep _ (fun _ => same _ _)).trans (fixed_at h hit i mark)

/-- A visit admits a single environment interpreting all of its SSA names. -/
def Holds {path : Routes cfg} (r : Ranked path) (value : Value → α) (pc : Nat) (s : Store α) :=
  ∃ history, Agrees r value history ∧ history pc = some s

theorem receive {path : Routes cfg} {r : Ranked path} (h : Agrees r tag old) (valid : Indexed cfg)
    (entry : path.enters pc e) (live : r.alive pc) (sent : Gives cfg tag old e s) : Holds r tag pc s :=
  ⟨_,h.enter entry live (sent.declares h) (sent.fixed h valid),by simp [remember]⟩

theorem Holds.initial {path : Routes cfg} {r : Ranked path} (valid : Indexed cfg)
    (entry : path.enters pc .entry) (live : r.alive pc) : Holds r tag pc (Dynamic.initial cfg tag) :=
  receive (old:=fun _ => none) (by intro pc s h; contradiction) valid entry live .start

theorem Holds.advance {path : Routes cfg} {r : Ranked path} (h : Holds r tag src s) (valid : Indexed cfg)
    (arc : path.enters pc (.from src side)) (live : r.alive pc) (sent : Advances cfg tag src side s t) :
    Holds r tag pc t := by
  obtain ⟨_,agrees,here⟩ := h
  exact receive agrees valid arc live (.transfer here sent)

theorem Holds.same {path : Routes cfg} {r : Ranked path} (h : Holds r tag pc s)
    (p : Names path pc i key) (q : Names path pc j key) : s i = s j := by
  obtain ⟨_,agrees,here⟩ := h
  obtain ⟨_,labels⟩ := agrees here
  exact Option.some.inj ((labels p).symm.trans (labels q))

end ViveProofs.Optimization.Naming.Dynamic
