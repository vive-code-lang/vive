-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Names

namespace ViveProofs.Scheduling.Admission.Groups
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (Denials)
open Scheduler (Activation)

abbrev Point := String × Nat
def point (a : Activation) : Point := (a.frame.proc.decl.name,a.frame.pc)
abbrev Jobs := List (Key × Point)
def keys (jobs : Jobs) : Denials := jobs.map Prod.fst
def positions (jobs : Jobs) : List Point := jobs.map Prod.snd

def mask (jobs : Jobs) : Mask := jobs.map (fun (_,n,i) => Gate.here n i)

theorem rejects (jobs : Jobs) (a : Activation) :
    (mask jobs).rejects a.frame.proc a.frame.pc ↔ point a ∈ positions jobs ∧ conditional a.frame.proc := by
  simp [Mask.rejects,Mask.touches,Mask.picks,Gate.here,mask,List.any_map,positions,point,Function.comp_def]
  constructor
  · exact fun ⟨⟨_,yes⟩,hit⟩ => ⟨hit,yes⟩
  · rintro ⟨⟨g,n,h⟩,yes⟩; exact ⟨⟨⟨g,n,_,h⟩,yes⟩,g,n,h⟩

/-- Enumerate denial sets in declaration order. Every subset of
    the listed lexical observations is a possible policy. -/
def subsets : List α → List (List α)
  | [] => [[]]
  | x::xs =>
    let tail := subsets xs
    tail ++ tail.map (x::·)

theorem selected (xs : List α) : xs.filter p ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih => cases h : p x <;> simp [subsets,h,ih]

theorem image (xs : List α) : subsets (xs.map f) = (subsets xs).map (List.map f) := by
  induction xs <;> simp_all [subsets,Function.comp_def]

theorem keys_iff (jobs : Jobs) :
    ds ∈ subsets (keys jobs) ↔ ∃ js ∈ subsets jobs, keys js = ds := by
  simp [keys,image]

theorem sublist (xs : List α) : d ∈ subsets xs ↔ d.Sublist xs := by
  induction xs generalizing d with
  | nil => simp [subsets]
  | cons a xs ih =>
    simp only [subsets,List.mem_append,List.mem_map,ih]
    constructor
    · intro h
      rcases h with h | ⟨d,h,rfl⟩
      · exact .cons _ h
      · exact .cons₂ _ h
    · intro h
      cases h with
      | cons _ h => exact .inl h
      | cons₂ _ h => exact .inr ⟨_,h,rfl⟩

end ViveProofs.Scheduling.Admission.Groups
