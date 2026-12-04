-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Export.Index

/-! Selection integrates call trees, cycle detection and frame sizes,
    with the same reason priorities used by the compiler. -/
namespace ViveProofs.Cost.Export

open Vive Vive.Source Vive.Surface.Export

open Surface.CallPlan (Mode expansions)

def Loop (i : Input) := CallPlan.Cyclic (physicalCalls i) i.entry ∨ CallPlan.Cyclic (authored i) i.entry

def Small (calls : Surface.CallPlan.Calls) (n : String) := ∃ k, CallPlan.Expansion calls n k ∧ k ≤ expansions

def SmallTrees (i : Input) := Small (authored i) i.entry ∧ Small (physicalCalls i) i.entry

theorem SmallTrees.acyclic (h : SmallTrees i) : ¬Loop i := by
  obtain ⟨⟨_,left,_⟩,⟨_,right,_⟩⟩ := h
  exact fun h => h.elim right.acyclic left.acyclic

def Budget (g : Graph) := ∃ rate, Account g.decls (nameOf g.root) g.physical.order.toList rate

def Feasible (i : Input) :=
  let index := i.frameIndex
  let order := (Surface.CallPlan.analyze index.physical i.entry).order.toList
  ∃ rate, Equations index.declarations i.entry order rate

theorem feasible (p : Prepared i g) (h : Indexed i.frameIndex) (normal : Bare i.frameIndex) (cycle : ¬ Loop i) :
    Budget g ↔ Feasible i := by
  have clear_ : (Surface.CallPlan.analyze (physicalCalls i) i.entry).recursive = false :=
    Bool.eq_false_iff.mpr (fun yes => cycle (.inl (CallPlan.recursive_cycle yes)))
  have order := CallPlan.postorder clear_
  have once := (CallPlan.inventory (physicalCalls i) i.entry).1.1
  have aligned := p.aligned h normal
  rw [p.physical,p.decls] at aligned
  simp only [Budget,p.decls,p.name h,p.physical,Feasible]
  exact exists_congr fun _ => solving order aligned once

def Priority (requested recursive small fits : Prop) : Reason → Prop
  | .requested => requested
  | .recursive => ¬requested ∧ recursive
  | .expansionLimit => ¬requested ∧ ¬recursive ∧ ¬small
  | .inlineLimit => ¬requested ∧ ¬recursive ∧ small ∧ ¬fits
  | .withinBudget => ¬requested ∧ ¬recursive ∧ small ∧ fits

def Planned (i : Input) (g : Graph) (m : Mode) := Priority (m = .shared) (Loop i) (SmallTrees i) (Budget g)

private theorem priority (shared rec_ big fits : Bool) (r : Reason) :
    (if shared then Reason.requested else if rec_ then .recursive else if big then .expansionLimit
      else if !fits then .inlineLimit else .withinBudget) = r ↔
    Priority shared rec_ (big = false) fits r := by
  cases r <;> cases shared <;> cases rec_ <;> cases big <;> cases fits <;> simp [Priority]

private theorem request (m : Mode) : (m == .shared) ↔ m = .shared := by cases m <;> simp <;> decide

theorem Prepared.loop (h : Prepared i g) : (g.physical.recursive || g.source.recursive) ↔ Loop i := by
  simp only [Bool.or_eq_true,h.physical,h.source,CallPlan.recursive_iff,Loop]

theorem Prepared.small (h : Prepared i g) :
    (g.source.counts.getD i.entry 1 > expansions || g.physical.counts.getD i.entry 1 > expansions) = false ↔
      SmallTrees i := by
  simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,Nat.not_lt,h.physical,h.source,CallPlan.inline_iff,SmallTrees,Small]

theorem selection (h : Prepared i g) (m : Mode) (r : Reason) :
    choose g i.entry m = r ↔ Planned i g m r := by
  have budget : fitsInline g ↔ Budget g := estimates_iff
  unfold choose Planned
  rw [priority,request,h.loop,h.small,budget]

theorem reason (h : Prepared i g) (aligned : Indexed i.frameIndex) (normal : Bare i.frameIndex) (m : Mode) (r : Reason) :
    choose g i.entry m = r ↔ Priority (m = .shared) (Loop i) (SmallTrees i) (Feasible i) r := by
  rw [selection h]
  by_cases cycle : Loop i
  · cases r <;> simp [Planned,Priority,cycle]
  simp only [Planned,feasible h aligned normal cycle]

private theorem preferred (r : Reason) : r.selected = .inline ↔ r = .withinBudget := by cases r <;> simp [Reason.selected]

/-- The ordinary compilation path selects inlining exactly when the
    caller allows it and both call trees and all frame estimates fit. -/
theorem inline_iff (p : Prepared i g) (aligned : Indexed i.frameIndex) (normal : Bare i.frameIndex) (m : Mode) :
    (choose g i.entry m).selected = .inline ↔ m ≠ .shared ∧ SmallTrees i ∧ Feasible i := by
  rw [preferred,reason p aligned normal,Priority]
  exact ⟨fun ⟨request,_,rest⟩ => ⟨request,rest⟩,fun ⟨request,small,budget⟩ => ⟨request,small.acyclic,small,budget⟩⟩

theorem folding (r : Reason) (m : Mode) :
    r.foldLeaves m ↔ m = .auto ∧ (r = .expansionLimit ∨ r = .inlineLimit) := by
  cases r <;> cases m <;> simp [Reason.foldLeaves] <;> decide

theorem folding_iff (p : Prepared i g) (aligned : Indexed i.frameIndex) (normal : Bare i.frameIndex) (m : Mode) :
    (choose g i.entry m).foldLeaves m ↔ m = .auto ∧ ¬Loop i ∧ ¬(SmallTrees i ∧ Feasible i) := by
  simp only [folding,reason p aligned normal,Priority]
  constructor
  · rintro ⟨hm,h⟩
    rcases h with h | h
    · exact ⟨hm,h.2.1,fun both => h.2.2 both.1⟩
    exact ⟨hm,h.2.1,fun both => h.2.2.2 both.2⟩
  rintro ⟨rfl,clear_,tooBig⟩
  by_cases small : SmallTrees i
  · exact ⟨rfl,.inr ⟨by simp,clear_,small,fun fits => tooBig ⟨small,fits⟩⟩⟩
  exact ⟨rfl,.inl ⟨by simp,clear_,small⟩⟩

end ViveProofs.Cost.Export
