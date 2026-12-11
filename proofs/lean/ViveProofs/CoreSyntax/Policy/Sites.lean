-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Inventory

/-! Each issued use comes from the header or a matching pair of
    source and code rows. A call with an effect limit contributes
    that exact requirement, regardless of control-flow reachability. -/
namespace ViveProofs.CoreSyntax.Policy.Inventory
open Vive.Core (CheckedProc Line ProcInstance)
open Vive.Core.Requirements (Use)
open Vive.Core.Effects (Permit)
open Vive.Core.Parallel (restrictions)

private def Source (q : CheckedProc) (lo : Nat) (lines : List Line) (u : Use) :=
  ∃ j : Nat, ∃ ln op, lines[j]? = some ln ∧ q.code[lo+j]? = some op ∧ u ∈ issued ln op

private theorem site_cons : Source q i (ln::ls) u ↔
    (∃ op, q.code[i]? = some op ∧ u ∈ issued ln op) ∨ Source q (i+1) ls u := by
  constructor
  · rintro ⟨j,l,op,row,ins,mem⟩
    cases j with
    | zero => cases row; exact .inl ⟨_,ins,mem⟩
    | succ j =>
      have idx : i+(j+1)=i+1+j := by omega
      rw [idx] at ins
      exact .inr ⟨j,l,op,row,ins,mem⟩
  · rintro (⟨op,ins,m⟩|⟨j,l,op,row,ins,mem⟩)
    · exact ⟨0,ln,op,rfl,ins,m⟩
    · have idx : i+(j+1)=i+1+j := by omega
      exact ⟨j+1,l,op,row,by rwa [idx],mem⟩

private theorem membership : u ∈ rows q i ls ↔ Source q i ls u := by
  induction ls generalizing i with
  | nil => simp [rows,Source]
  | cons ln ls ih =>
    rw [rows]
    by_cases bound : i < q.code.size
    · rw [if_pos bound,site_cons,List.mem_append,ih]
      rw [getElem!_pos q.code i bound]
      simp [bound,or_comm]
    · rw [if_neg bound]
      constructor
      · simp
      · rintro ⟨j,_,_,_,hit,_⟩
        have ok := (Array.getElem?_eq_some_iff.mp hit).1
        omega

def Site (q : CheckedProc) (pc : Nat) (use : Use) :=
  ∃ ln ins, q.decl.body[pc]? = some ln ∧ q.code[pc]? = some ins ∧ use ∈ issued ln ins

theorem uses_iff : u ∈ restrictions q ↔ (∃ i, Site q i u) ∨ u ∈ initial q := by
  rw [restrictions_eq,List.mem_append,membership]
  simp only [Source,Site,Nat.zero_add,Array.getElem?_toList]

def Limited (q : CheckedProc) (pc : Nat) (ln : Line) (app : ProcInstance) (ps : List Permit) :=
  q.decl.body[pc]? = some ln ∧ ln.effectLimit = some ps ∧
    ∃ args windows y n, q.code[pc]? = some (.step (.call app.name app.types args windows) y n)

theorem Limited.submitted (s : Limited q pc ln app ps) : restricted ln.location app.name app.types ps ∈ restrictions q := by
  obtain ⟨hit,limit,_,_,_,_,op⟩ := s
  apply uses_iff.mpr
  exact .inl ⟨pc,ln,_,hit,op,by simp [issued,limit]⟩

theorem permitted_iff (form : (u : Use).goal = .restricted app (.allows ps)) :
    u ∈ restrictions q ↔ ∃ pc ln, Limited q pc ln app ps ∧ u = restricted ln.location app.name app.types ps := by
  constructor
  · intro mem
    rcases uses_iff.mp mem with ⟨pc,ln,op,row,inst,here⟩ | start
    · unfold issued at here
      split at here
      case h_2 => simp at here
      rename_i name types args windows y n shape
      rcases List.mem_append.mp here with left | right
      · split at left
        · obtain rfl := List.mem_singleton.mp left
          cases form
        · cases left
      · cases h : ln.effectLimit with
        | none => simp [h] at right
        | some limit =>
          simp [h] at right
          subst u
          simp [restricted] at form
          obtain ⟨rfl,rfl⟩ := form
          exact ⟨pc,ln,⟨row,h,_,_,_,_,inst⟩,rfl⟩
    · unfold initial at start
      split at start
      · obtain rfl := List.mem_singleton.mp start
        cases form
      · cases start
  · rintro ⟨_,_,call_,rfl⟩
    exact call_.submitted

end ViveProofs.CoreSyntax.Policy.Inventory
