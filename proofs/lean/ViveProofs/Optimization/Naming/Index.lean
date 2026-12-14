-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Builder

/-! The straight-line index extends the same storage columns and head map in instruction order. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
abbrev Preds := Array (List Edge)
abbrev Column := Array (Nat × Definition)
abbrev Columns := Array Column
abbrev Group := Array Nat × Columns

theorem inline_before (h : inlineBefore code preds pc = some k) :
    k+1=pc ∧ preds[pc]! = [.from k .success] := by
  unfold inlineBefore at h
  split at h <;> try contradiction
  rename_i prev eq
  split at h <;> try contradiction
  rename_i same
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases Option.some.inj h
  exact ⟨by simpa using same,eq⟩

def appendWrite (prev : Nat) (columns : Columns) (item : Nat × Definition) :=
  columns.modify item.1 (·.push (prev,item.2))

def extend (prev : Nat) (writes : List (Nat × Definition)) (columns : Columns) :=
  writes.foldl (appendWrite prev) columns

def grow (code : Array Vive.Core.Instr) (preds : Preds) (effects : Array SiteEffects) (s : Group) (pc : Nat) : Group :=
  match inlineBefore code preds pc with
  | none => s
  | some prev => ⟨s.1.set! pc s.1[prev]!,extend prev effects[prev]!.success s.2⟩

def init (n width : Nat) : Group := ⟨Array.range n,Array.replicate width #[]⟩

def positions (n : Nat) := List.range' 1 (n-1)

theorem foldInvariant {P : Nat → α → Prop} (step : (i : Nat) → i < n → α → α)
    (base : P 0 start) (next : ∀ i h s, P i s → P (i+1) (step i h s)) :
    P n (n.fold step start) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Nat.fold_succ]
    exact next _ _ _ (ih _ (fun i _ => next i _))

theorem foldRange (n : Nat) (step : α → Nat → α) (start : α) :
    n.fold (fun i _ s => step s i) start = (List.range n).foldl step start := by
  induction n <;> simp [List.range_succ, *]

theorem foldInterval (lo hi : Nat) (step : α → Nat → α) (start : α) :
    (lo,hi).foldI (fun i _ _ s => step s i) start = (List.range' lo (hi-lo)).foldl step start := by
  rw [Prod.foldI,List.range'_eq_map_range,List.foldl_map]
  exact foldRange _ (fun s i => step s (lo+i)) _

private def grouped (cfg : CFG) : Group := ⟨cfg.heads,cfg.writes⟩

theorem index_eq (entry : Array Bool) (code : Array Vive.Core.Instr) (effects preds) :
    grouped (CFG.index entry code effects preds) =
      (positions code.size).foldl (grow code preds effects) (init code.size entry.size) := by
  exact foldInterval 1 code.size (grow code preds effects) (init code.size entry.size)

end ViveProofs.Optimization.Naming
