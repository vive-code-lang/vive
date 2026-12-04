-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Symbol

/-! Shortest entry paths rank the provisional parameters by their first possible visits. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
inductive Walk {cfg : CFG} (path : Routes cfg) : Nat → Nat → Prop where
  | entry (link : path.enters pc .entry) : Walk path 1 pc
  | next (before : Walk path n src) (arc : path.enters pc (.from src side)) : Walk path (n+1) pc

def Reached {cfg : CFG} (path : Routes cfg) (pc : Nat) := ∃ k, Walk path k pc

private theorem least {P : Nat → Prop} (yes : P n) : ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ m < n, P m
    · obtain ⟨m,lt,h⟩ := lower
      exact ih _ lt h
    exact ⟨n,yes,fun k h => Nat.le_of_not_gt (fun lt => lower ⟨k,lt,h⟩)⟩

theorem Reached.least {path : Routes cfg} (h : Reached path pc) :
    ∃ n, Walk path n pc ∧ ∀ k, Walk path k pc → n ≤ k := by
  obtain ⟨n,found⟩ := h
  exact Dynamic.least (P:=fun i => Walk path i pc) found

noncomputable def depth {cfg : CFG} (path : Routes cfg) (pc : Nat) := by
  classical
  exact if h : Reached path pc then h.least.choose else 0

theorem minimum {path : Routes cfg} (h : Reached path pc) :
    Walk path (depth path pc) pc ∧ ∀ k, Walk path k pc → depth path pc ≤ k := by
  simp only [depth,dif_pos h]
  exact h.least.choose_spec

def PrimitiveWrites (cfg : CFG) := ∀ {k : Nat} {side i v}, (i,.value v) ∈ changes cfg.effects[k]! side → Ground v

noncomputable def ranked (path : Routes cfg) (writes : PrimitiveWrites cfg) : Ranked path where
  alive := Reached path
  rank := depth path
  ordinary := writes
  earlier pc seen := by
    have best := (minimum seen).1
    generalize depth path pc = k at best ⊢
    cases best with
    | entry e => exact ⟨.entry,e,trivial,Nat.zero_lt_one⟩
    | next prev e =>
      have h : Reached path _ := ⟨_,prev⟩
      exact ⟨_,e,h,Nat.lt_succ_of_le ((minimum h).2 _ prev)⟩

end ViveProofs.Optimization.Naming.Dynamic
