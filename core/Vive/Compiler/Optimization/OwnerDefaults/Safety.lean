-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Reader

/-! A finite interval review establishes a condition at every point where
    control might still encounter an omitted cell. It covers arbitrarily
    many laps of a loop and discharges an obligation after a literal store. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core

def Action.Permits (k : Nat) (allowed : Site → Prop) : Action → Prop
  | .pass next => ∀ p ∈ next, allowed p
  | .read i next => k ≠ i ∧ allowed next
  | .write i next => k ≠ i → allowed next

theorem Action.Permits.map {f h : Site → Prop} {a : Action} (m : ∀ p, f p → h p)
    (permit : a.Permits k f) : a.Permits k h := by
  cases a with
  | pass _ => exact fun p mem => m p (permit p mem)
  | read _ _ => exact ⟨permit.1,m _ permit.2⟩
  | write _ _ => exact fun diff => m _ (permit diff)

def Closed (g : Checked) (words k : Nat) (allowed : Site → Prop) :=
  ∀ p, allowed p → ∃ a, action g words p = some a ∧ a.Permits k allowed

def Safe (g : Checked) (words k : Nat) (p : Site) :=
  ∃ allowed, allowed p ∧ Closed g words k allowed

theorem Safe.unfold (safe : Safe g words k p) :
    ∃ a, action g words p = some a ∧ a.Permits k (Safe g words k) := by
  obtain ⟨allowed,h,closed⟩ := safe
  obtain ⟨a,got,ok⟩ := closed p h
  exact ⟨a,got,ok.map (fun _ m => ⟨allowed,m,closed⟩)⟩

private def contains (xs : List Segment) (k : Nat) (p : Site) :=
  ∃ r, (p,r) ∈ xs ∧ Includes r k

private theorem transfer {a : Action} (ok : a.regions r = .ok xs) (inside : Includes r k) :
    a.Permits k (contains xs k) := by
  cases a with
  | pass next =>
    cases Except.ok.inj ok
    exact fun p mem => ⟨r,List.mem_map.mpr ⟨p,mem,rfl⟩,inside⟩
  | read i next =>
    unfold Action.regions at ok
    dsimp only at ok
    split at ok
    · contradiction
    · rename_i outside
      cases Except.ok.inj ok
      exact ⟨fun eq => outside (eq ▸ inside),r,List.mem_cons_self,inside⟩
  | write i next =>
    cases Except.ok.inj ok
    intro distinct
    have cut : ¬ Includes (i,i+1) k := by simp only [Includes]; omega
    obtain ⟨t,hit,member⟩ := remove_iff.mpr ⟨inside,cut⟩
    exact ⟨t,List.mem_map.mpr ⟨t,hit,rfl⟩,member⟩

theorem reviewed (hit : review g p words ranges = .ok xs) :
    (∀ r ∈ ranges, r.1 < r.2 ∧ r.2 ≤ words) ∧
    ∀ k, k < words → ¬ Covered ranges k → Safe g words k p := by
  unfold review at hit
  split at hit
  · rename_i valid
    refine ⟨by simpa using valid,?_⟩
    intro k bound missing
    obtain ⟨_,reach,closed⟩ := Analysis.Reachable.reachableFromRoots_exact hit
    refine ⟨contains xs k,?_,?_⟩
    · obtain ⟨r,member,inside⟩ := omitted_iff.mpr ⟨bound,missing⟩
      exact ⟨r,(reach _).mpr (.root (List.mem_map.mpr ⟨r,member,rfl⟩)),inside⟩
    · rintro q ⟨r,h,inside⟩
      obtain ⟨next,run,all⟩ := closed _ h
      unfold edges at run
      cases step : action g words q with
      | none => simp [step] at run
      | some a =>
        simp only [step] at run
        refine ⟨a,rfl,(transfer run inside).map ?_⟩
        rintro v ⟨sub,hs,mem⟩
        exact ⟨sub,all _ hs,mem⟩
  · contradiction

end Vive.Compiler.Optimization.OwnerDefaults
