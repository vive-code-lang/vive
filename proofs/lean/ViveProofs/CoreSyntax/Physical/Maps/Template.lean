-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Replace.Reader

/-! A layout template name consists of identifier characters and
    balanced interpolation groups. Opening a group starts an
    identifier position, and closing a group fills one position
    in the enclosing name. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Grammar.Lexical (Initial Subsequent)
open Header (Name)

local instance : Decidable (Initial c) := by unfold Initial; infer_instance
local instance : Decidable (Subsequent c true) := by unfold Subsequent; infer_instance

abbrev State := Option (Nat × Bool)

def step : State → Char → State
  | none, _ => none
  | some (depth,fresh), c =>
    if c = '{' then some (depth+1,true)
    else if c = '}' then if depth ≠ 0 ∧ fresh = false then some (depth-1,false) else none
    else if Initial c ∨ (fresh = false ∧ Subsequent c true) then some (depth,false) else none

def ValidTemplate (s : String) := s.toList.foldl step (some (0,true)) = some (0,false)

instance : Decidable (ValidTemplate s) := by unfold ValidTemplate; infer_instance

def marker (s : String) := "{" ++ s ++ "}"

private theorem disabled (xs : List Char) : xs.foldl step none = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem plain (c : Char) (h : Subsequent c true) : c ≠ '{' ∧ c ≠ '}' := by
  have l : ¬ Subsequent '{' true := by decide
  have r : ¬ Subsequent '}' true := by decide
  exact ⟨fun eq => l (eq ▸ h),fun eq => r (eq ▸ h)⟩

private theorem rest {xs : List Char} (h : ∀ c ∈ xs, Subsequent c true) :
    (xs : List Char).foldl step (some (d,false)) = some (d,false) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have ok := h c (.head _)
    obtain ⟨l,r⟩ := plain _ ok
    simp only [List.foldl_cons,step,l,r,ok,true_and,or_true,if_false,if_true]
    exact ih (fun x mem => h x (.tail _ mem))

private theorem identifier (h : Name s) (d : Nat) (fresh : Bool) :
    s.toList.foldl step (some (d,fresh)) = some (d,false) := by
  unfold Name Grammar.Lexical.Name at h
  split at h
  · contradiction
  · rename_i c cs eq
    obtain ⟨first,tail⟩ := h
    obtain ⟨l,r⟩ := plain _ (.inl first)
    rw [eq]
    simp only [List.foldl_cons,step,l,r,first,true_or,if_false,if_true]
    exact rest tail

theorem unmarked (h : Name s) : ValidTemplate s := identifier h 0 true

private theorem effect (n : Name param) (t : Name tag) (start : State) :
    (marker param).toList.foldl step start = tag.toList.foldl step start := by
  cases start with
  | none => rw [disabled,disabled]
  | some st =>
    obtain ⟨d,b⟩ := st
    rw [identifier t]
    change (('{'::param.toList) ++ ['}']).foldl step (some (d,b)) = _
    rw [List.foldl_append,List.foldl_cons]
    change ['}'].foldl step (param.toList.foldl step (some (d+1,true))) = _
    rw [identifier n]
    simp [step]

theorem substitution {s : String} (key : Name param) (val : Name tag) :
    ValidTemplate (s.replace (marker param) tag) ↔ ValidTemplate s := by
  have nonempty : (marker param).toList ≠ [] := by intro absurd; cases absurd
  have replacement := Text.replacement s _ tag nonempty
  unfold ValidTemplate
  rw [replacement.scan step (effect key val)]

end ViveProofs.CoreSyntax.Physical.Maps
