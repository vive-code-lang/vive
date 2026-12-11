-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Lists
import ViveProofs.Parser.Cursor

/-! Claiming declaration names in source order. A grouped projection
claims each of its members in the same namespace as ordinary declarations.
The caller can carry an initial set of reserved and previously seen names. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Cursor Token Parse)
open Vive.Surface.Parser (claimBy duplicate)
open Std (HashSet)

def keys (xs : List (Token × α)) : List String := xs.map (·.1.text)

def ChecksKeys (p : HashSet String → Parse (Token × α)) (r : Cursor → (Token × α) → Cursor → Prop) :=
  ∀ ns s x t, Reads (p ns) s x t ↔ r s x t ∧ ns.contains x.1.text = false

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

private def claim (key : α → Token) (message : Token → String) (seen : HashSet String) (x : α) : Parse (HashSet String) := do
  let name := key x
  if seen.contains name.text then duplicate name (message name)
  return seen.insert name.text

private theorem claim_list {names : List α} : Reads (names.foldlM (claim key message) seen) s used t ↔
    Claims seen (names.map (fun x => (key x).text)) used ∧ s = t := by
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

theorem claimBy_iff : Reads (claimBy seen names key message) s used t ↔
    Claims seen (names.toList.map (fun x => (key x).text)) used ∧ s = t := by
  unfold claimBy
  rw [← Array.foldlM_toList]
  exact claim_list

theorem empty_claims : (∃ used, Claims ∅ xs used) ↔ xs.Nodup := by
  constructor
  · rintro ⟨_,h⟩; exact h.fresh.1
  · intro n
    have fresh : Fresh ∅ xs := ⟨n, by simp⟩
    exact ⟨_,fresh.claims⟩

end ViveProofs.Parser.Declarations
