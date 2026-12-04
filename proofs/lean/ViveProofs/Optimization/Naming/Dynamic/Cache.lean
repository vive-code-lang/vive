-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Symbol

/-! The latest frame at each dominating parameter explains every incoming operand. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
abbrev Store (α : Type) := Nat → α
abbrev Cache (α : Type) := Nat → Option (Store α)

def denotes (value : Value → α) (history : Cache α) : Value → Option α
  | .param pc i => (history pc).map (· i)
  | key => some (value key)

theorem ground (base : Ground key) : denotes value history key = some (value key) := by
  cases key <;> first | rfl | contradiction

def Declares (path : Routes cfg) (value : Value → α) (history : Cache α) (at_ : Point) (s : Store α) :=
  ∀ {i key}, Symbol path at_ i key → denotes value history key = some (s i)

def Agrees {path : Routes cfg} (r : Ranked path) (value : Value → α) (history : Cache α) :=
  ∀ {pc s}, history pc = some s → r.alive pc ∧ Declares path value history (.site pc) s

theorem Agrees.redirect {path : Routes cfg} {r : Ranked path} (h : Agrees r value history)
    (cell : denotes value history (.param pc i) = some x) (to_ : Names path pc i key) : denotes value history key = some x := by
  obtain ⟨s,found,eq⟩ := Option.map_eq_some'.mp cell
  rw [←eq]
  exact (h found).2 to_

/-- Retain earlier parameter snapshots that may dominate this site,
    replacing this site's snapshot with the arriving frame. -/
def remember (rank : Nat → Nat) (pc : Nat) (s : Store α) (history : Cache α) (site : Nat) :=
  if site = pc then some s else if rank site < rank pc then history site else none

theorem remember_cell (lo : Lower r n key) (lt : n < r.rank pc) :
    denotes value (remember r.rank pc s history) key = denotes value history key := by
  cases key <;> try rfl
  rename_i j i
  have seen := lo.2
  have prior : r.rank j < r.rank pc := by omega
  have ne : j ≠ pc := fun h => by cases h; omega
  simp [denotes,remember,ne,prior]

theorem Agrees.kept {path : Routes cfg} {r : Ranked path} (h : Agrees r value history) (other : q ≠ pc)
    (found : remember r.rank pc s history q = some previous) :
    r.alive q ∧ Declares path value (remember r.rank pc s history) (.site q) previous := by
  simp only [remember,other,if_false] at found
  split at found <;> try contradiction
  rename_i lo
  obtain ⟨live,all⟩ := h found
  refine ⟨live,fun symbol => ?_⟩
  rw [remember_cell (symbol.rank r live) lo]
  exact all symbol

def Fixed (cfg : CFG) (tag : Value → α) (s : Store α) :=
  ∀ i, cfg.fixedInputs[i]! = true → s i = tag (.input i)

private theorem current {path : Routes cfg} {r : Ranked path} (h : Agrees r value old)
    (entry : path.enters pc e) (live : r.alive pc) (sent : Declares path value old (.exit e) s) (stable : Fixed cfg value s) :
    Declares path value (remember r.rank pc s old) (.site pc) s := by
  intro i key named
  let fresh := remember r.rank pc s old
  generalize eq : Point.site pc = pos at named
  induction named <;> try contradiction
  case fixed mark => cases eq; rw [stable _ mark]; rfl
  case current => cases eq; simp [denotes,remember]
  case common pick inputs all _ =>
    cases eq
    obtain ⟨n,lt,known⟩ := common_rank r live pick inputs all
    rw [remember_cell known lt]
    have got := sent (inputs e entry)
    rcases all e entry with self | key
    · rw [self] at got
      exact h.redirect got (.common pick inputs all)
    rwa [key] at got
  case column pick left right _ _ =>
    cases eq
    have same := (sent (right e entry)).symm.trans (sent (left e entry))
    simpa [denotes,remember] using same
  case redirect pos i k j w prior final first second =>
    have hit := first eq
    obtain ⟨f,at_,equal⟩ := Option.map_eq_some'.mp hit
    rw [←equal]
    by_cases same : k = pc
    · subst k
      have : s = f := by simpa [remember] using at_
      cases this
      exact second rfl
    exact (h.kept same at_).2 final

theorem Agrees.enter {path : Routes cfg} {r : Ranked path} (h : Agrees r value old)
    (entry : path.enters pc e) (live : r.alive pc) (sent : Declares path value old (.exit e) s) (stable : Fixed cfg value s) :
    Agrees r value (remember r.rank pc s old) := by
  intro q previous at_
  by_cases eq : q = pc
  · subst q
    have : s = previous := by simpa [remember] using at_
    cases this
    exact ⟨live,current h entry live sent stable⟩
  exact h.kept eq at_

end ViveProofs.Optimization.Naming.Dynamic
