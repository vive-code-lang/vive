-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Items
import ViveProofs.Parser.Cursor

/-! Claiming declaration names in source order. A grouped projection
claims each of its members in the same namespace as ordinary declarations.
The caller can carry an initial set of reserved and previously seen names. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Cursor Token Decl Parse)
open Vive.Surface.Parser (entries claimNames duplicate)
open Std (HashSet)

def namesOf (d : Decl) := (entries d.name d.value).toList.map (·.text)

inductive Claims : HashSet String → List String → HashSet String → Prop
  | nil : Claims seen [] seen
  | cons (fresh : seen.contains x = false) (rest : Claims (seen.insert x) xs used) :
      Claims seen (x :: xs) used

theorem Claims.append (h : Claims seen xs mid) (tail : Claims mid ys used) : Claims seen (xs ++ ys) used := by
  induction h with
  | nil => exact tail
  | cons fresh _ ih => exact .cons fresh (ih tail)

theorem Claims.split (h : Claims seen (xs ++ ys) used) : ∃ mid, Claims seen xs mid ∧ Claims mid ys used := by
  induction xs generalizing seen with
  | nil => exact ⟨seen,.nil,h⟩
  | cons x xs ih =>
    cases h with
    | cons fresh rest =>
      obtain ⟨mid,head,last⟩ := ih rest
      exact ⟨mid,.cons fresh head,last⟩

theorem Claims.finalSet (h : Claims seen xs used) : used = xs.foldl (·.insert ·) seen := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Claims.keys (h : Claims seen xs used) : used.contains n ↔ n ∈ xs ∨ seen.contains n := by
  induction h with
  | nil => simp
  | cons _ _ ih =>
    rw [ih,HashSet.contains_insert]
    simp only [beq_iff_eq, Bool.or_eq_true,List.mem_cons]
    simp only [eq_comm,or_assoc,or_left_comm,or_comm]

def Fresh (seen : HashSet String) (xs : List String) :=
  xs.Nodup ∧ ∀ k ∈ xs, seen.contains k = false

theorem fresh_cons : Fresh ns (x :: xs) ↔ ns.contains x = false ∧ Fresh (ns.insert x) xs := by
  unfold Fresh
  rw [List.nodup_cons]
  simp only [HashSet.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.forall_mem_cons]
  constructor
  · rintro ⟨⟨uniq,tail⟩,head,disjoint⟩
    exact ⟨head,tail,fun k hk => ⟨fun eq => uniq (eq ▸ hk),disjoint k hk⟩⟩
  · rintro ⟨head,tail,disjoint⟩
    exact ⟨⟨fun h => (disjoint _ h).1 rfl,tail⟩,head,fun k hk => (disjoint k hk).2⟩

theorem Claims.fresh (h : Claims seen xs used) : Fresh seen xs := by
  induction h with
  | nil => simp [Fresh]
  | cons fresh _ ih => exact fresh_cons.mpr ⟨fresh,ih⟩

theorem Fresh.claims (h : Fresh seen xs) : Claims seen xs (xs.foldl (·.insert ·) seen) := by
  induction xs generalizing seen with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := fresh_cons.mp h
    exact .cons fresh (ih tail)

private def claim (seen : HashSet String) (name : Token) : Parse (HashSet String) := do
  if seen.contains name.text then duplicate name s!"duplicate declaration {name.text}"
  return seen.insert name.text

private theorem claim_list : Reads (names.foldlM claim seen : Parse (HashSet String)) s used t ↔
    Claims seen ((names : List Token).map (·.text)) used ∧ s = t := by
  induction names generalizing seen s with
  | nil =>
    simp
    intro _
    exact ⟨fun e => by cases e; exact .nil, fun h => by cases h; rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons,reads_bind]
    simp [claim,duplicate,reads_ite,ih,and_assoc,exists_and_left]
    constructor
    · rintro ⟨fresh,tail,eq⟩
      exact ⟨.cons fresh tail,eq⟩
    · rintro ⟨claims,eq⟩
      cases claims with | cons fresh tail => exact ⟨fresh,tail,eq⟩

theorem claimNames_iff : Reads (claimNames seen names) s used t ↔
    Claims seen (names.toList.map (·.text)) used ∧ s = t := by
  unfold claimNames
  rw [← Array.foldlM_toList]
  exact claim_list

end ViveProofs.Parser.Declarations
