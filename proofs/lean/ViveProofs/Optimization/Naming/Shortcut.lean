-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Index

/-! A cached predecessor crosses only singleton predecessors with no writes on either exit. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
abbrev Effects := Array SiteEffects

def traversable (preds : Preds) (effects : Effects) (pc prev : Nat) : Bool :=
  prev < pc && effects[prev]!.success.isEmpty && effects[prev]!.refusal.isEmpty && (preds[prev]! matches [_])

def earlierLink (preds : Preds) (effects : Effects) (pc : Nat) : Edge → Option Nat
  | .entry => none
  | .from prev _ =>
    if traversable preds effects pc prev then some prev else none

def shortcut (preds : Preds) (effects : Effects) (s : Array Edge) (pc : Nat) : Array Edge :=
  match preds[pc]! with
  | [e] => s.set! pc ((earlierLink preds effects pc e).elim e (fun prev => s[prev]!))
  | _ => s

private theorem stream (step : Nat → Array Edge → Id (ForInStep (Array Edge)))
    (one : ∀ k a, step k a = .yield (shortcut preds effects a k)) :
    forIn [:n] s step = (List.range n).foldl (shortcut preds effects) s := by
  have same : step = fun k a => pure (.yield (shortcut preds effects a k)) := funext fun k => funext (one k)
  rw [same,Std.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  simp [List.range_eq_range',Std.Range.size]

theorem incoming_eq (entry : Array Bool) (code : Array Vive.Core.Instr) (effects preds) :
    (CFG.index entry code effects preds).sharedIncoming =
      (List.range code.size).foldl (shortcut preds effects) (Array.replicate code.size .entry) := by
  simp only [CFG.index,Id.run,Id.bind_eq,Id.pure_eq]
  apply stream
  intro pc s
  unfold shortcut earlierLink
  split <;> try rfl
  rename_i e hit
  simp only [hit]
  cases e <;> try rfl
  rename_i prev side
  change ForInStep.yield (s.set! pc (if traversable preds effects pc prev then s[prev]! else .from prev side)) =
    ForInStep.yield (s.set! pc ((if traversable preds effects pc prev then some prev else none).elim (.from prev side) (fun j => s[j]!)))
  cases traversable preds effects pc prev <;> rfl
  all_goals split <;> simp_all

inductive Direct (preds : Preds) (effects : Effects) : Nat → Edge → Prop where
  | atEdge (only_ : preds[pc]! = [e]) : Direct preds effects pc e
  | skip (only_ : preds[pc]! = [.from prev exit])
      (success : effects[prev]!.success = []) (refusal : effects[prev]!.refusal = [])
      (before : Direct preds effects prev e) : Direct preds effects pc e

private theorem earlier (hit : earlierLink preds effects pc e = some j) :
    ∃ side prev, e = .from j side ∧ j < pc ∧ effects[j]!.success = [] ∧ effects[j]!.refusal = [] ∧ preds[j]! = [prev] := by
  cases e <;> try contradiction
  simp only [earlierLink] at hit
  split at hit <;> try contradiction
  rename_i guard_
  cases Option.some.inj hit
  simp only [traversable,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at guard_
  obtain ⟨⟨⟨lt,yes⟩,no⟩,one⟩ := guard_
  split at one <;> try contradiction
  exact ⟨_,_,rfl,lt,yes,no,by assumption⟩

private theorem outside (s : Array Edge) (diff : pc ≠ j) :
    (shortcut preds effects s pc)[j]! = s[j]! := by
  unfold shortcut
  split <;> simp [getElem!_def,Array.getElem?_setIfInBounds,diff]

private theorem inside (s : Array Edge) (one : preds[pc]! = [e]) (bound : pc < s.size) :
    (shortcut preds effects s pc)[pc]! = (earlierLink preds effects pc e).elim e (fun prev => s[prev]!) := by
  rw [shortcut,one]
  simp [getElem!_def,Array.getElem?_setIfInBounds,bound]

private def Links (preds : Preds) (effects : Effects) (s : Array Edge) (n : Nat) :=
  ∀ pc < n, ∀ e, preds[pc]! = [e] → Direct preds effects pc s[pc]!

private theorem extends_ (h : Links preds effects s n) (bound : n < s.size) :
    Links preds effects (shortcut preds effects s n) (n+1) := by
  intro pc lt e one
  by_cases eq : n = pc
  case neg =>
    rw [outside _ eq]
    exact h pc (by omega) e one
  subst pc
  rw [inside _ one bound]
  cases test : earlierLink preds effects n e
  · exact .atEdge one
  obtain ⟨side,prev,rfl,lo,yes,no,only_⟩ := earlier test
  exact .skip one yes no (h _ lo prev only_)

private theorem size (s : Array Edge) : (shortcut preds effects s n).size = s.size := by
  unfold shortcut
  split <;> simp

private theorem built (s : Array Edge) (bound : n ≤ s.size) :
    let vs := (List.range n).foldl (shortcut preds effects) s
    vs.size = s.size ∧ Links preds effects vs n := by
  induction n with
  | zero => exact ⟨rfl,by simp [Links]⟩
  | succ n ih =>
    obtain ⟨length,links⟩ := ih (by omega)
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨(size _).trans length,extends_ links (by rw [length]; omega)⟩

theorem direct (entry : Array Bool) (code : Array Vive.Core.Instr) (effects preds) (bound : pc < code.size)
    (one : preds[pc]! = [e]) :
    Direct preds effects pc (CFG.index entry code effects preds).sharedIncoming[pc]! := by
  rw [incoming_eq]
  exact (built (Array.replicate code.size .entry) (by simp)).2 pc bound _ one

end ViveProofs.Optimization.Naming
