-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Resolved.Outputs
import ViveProofs.CoreSyntax.Header.Fields

/-! A result explicitly marked vacant belongs to the set of
    mentioned slots, so it participates in duplicate checking.
    The published live-name list excludes that slot. -/
namespace ViveProofs.CoreSyntax.Vacancy
open Resolved (ResultToken Mention Mentions Outputs published)
open Header (Name)
open Vive.Source (Exit Signature)

def token (name : String) := name ++ ":vacant"

def Declared (e : Exit) (name : String) := Name name ∧ token name ∈ e.fields

theorem spelling (n : Name name) : ResultToken (token name) name (some "vacant") := by
  apply Text.Delimited.two.mpr
  exact ⟨rfl,n.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide),by decide⟩

theorem plain (n : Name name) :
    (token name).startsWith "@" = false ∧ (token name).startsWith "%" = false :=
  n.unmarked (after := ":vacant".toList) rfl

theorem status (m : Mention r ps args e (token name) key live) (n : Name name) : key = name ∧ live = false := by
  obtain ⟨_,_,form,_,occupancy⟩ := m
  have eq := Except.ok.inj ((Resolved.exitSlot_iff.mpr form).symm.trans (Resolved.exitSlot_iff.mpr (spelling n)))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨rfl,by simpa [Resolved.Occupied] using occupancy⟩

private theorem found (h : Mentions r ps args e ws slots) (mem : token name ∈ ws) (n : Name name) :
    (name,false) ∈ slots := by
  induction h with
  | nil => contradiction
  | grant tag _ ih =>
    rcases List.mem_cons.mp mem with rfl | hit
    · rw [(plain n).1] at tag; cases tag
    · exact ih hit
  | slot _ chosen _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | hit
    · obtain ⟨rfl,rfl⟩ := status chosen n
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hit)

private theorem distinct (h : Mentions r ps args e ws slots) : (n,false) ∈ slots → (n,true) ∉ slots := by
  induction h with
  | nil => simp
  | grant _ _ ih => exact ih
  | slot _ _ once _ ih =>
    simp only [List.mem_cons]
    rintro (x | a) (y | b)
    · cases x; cases y
    · cases x; exact once (List.mem_map_of_mem b)
    · cases y; exact once (List.mem_map_of_mem a)
    · exact ih a b

theorem omitted (h : Outputs r ps args fields e live) (vacant : Declared e n) : n ∉ live := by
  obtain ⟨slots,typed,rfl⟩ := h
  have q := found typed (List.mem_append_right _ vacant.2) vacant.1
  intro mem
  obtain ⟨⟨name,active⟩,where_,flag⟩ := List.mem_filterMap.mp mem
  cases active <;> cases flag
  exact distinct typed q where_

end ViveProofs.CoreSyntax.Vacancy
