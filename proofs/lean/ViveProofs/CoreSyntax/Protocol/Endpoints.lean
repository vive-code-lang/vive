-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Pick

/-! Channel rights consist of zero or one occurrence of each
    endpoint marker. Passing either requires importing channel. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Channel (Rights)
open Vive.Std (Library)
open Vive.Std.GrantSyntax (splitRights)

def Only (ws : List String) := ∀ w ∈ ws, w.startsWith "@"
def Endpoints (ws : List String) := ∀ w ∈ ws, w = "@tx" ∨ w = "@rx"
def rights (ws : List String) : Rights := ⟨ws.contains "@tx",ws.contains "@rx"⟩
def pad (ws : List String) := if ws.isEmpty then ["-"] else ws

theorem Only.rest (markers : Only ws) (p : String) : Only (Protocol.rest p ws) :=
  fun _ m => markers _ (List.mem_filter.mp m).1

private theorem first_bad (ws : List String) :
    ws.find? (fun n => n != "@tx" && n != "@rx") = none ↔ Endpoints ws := by
  simp [List.find?_eq_none,Endpoints]
  constructor
  · intro all w mem; by_cases eq : w = "@tx"
    · exact .inl eq
    · exact .inr (all w mem eq)
  · exact fun all w m => (all w m).resolve_left

private theorem partition (only : Only ws) : ws.partition (·.startsWith "@") = (ws,[]) := by
  rw [List.partition_eq_filter_filter,List.filter_eq_self.mpr only]
  have other : ws.filter (!·.startsWith "@") = [] := List.filter_eq_nil_iff.mpr (by simpa [Only] using only)
  simp only [Function.comp_def,other]

private theorem empty (imports : List Library) : splitRights imports (pad []) = .ok ([],rights []) := by
  have no : "-".startsWith "@" = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,h⟩ := (Text.startsWith_iff _ _).mp yes
    exact absurd (List.cons.inj h).1 (show '-' ≠ '@' by decide)
  simp [pad,rights,splitRights,List.partition_eq_filter_filter,Function.comp_def,no,pure,Except.pure,bind,Except.bind]

private theorem declared (only : Only ws) : splitRights imports (pad ws) = .ok (slots,ends) ↔
    slots = [] ∧ Endpoints ws ∧ ws.Nodup ∧ (ws ≠ [] → Library.channel ∈ imports) ∧ ends = rights ws := by
  by_cases no : ws = []
  · subst ws; simp [empty,Endpoints,eq_comm]
  have raw : pad ws = ws := by simp [pad,no]
  rw [raw,splitRights,partition only,←first_bad]
  have full : ws.isEmpty = false := by simpa
  dsimp only
  cases good : ws.find? (fun n => n != "@tx" && n != "@rx") <;>
    by_cases own : Library.channel ∈ imports <;> by_cases unique : ws.Nodup <;>
    simp [no,full,Library.requireImport,own,unique,rights,pure,Except.pure,bind,Except.bind]
  simp [eq_comm]

private theorem combinations (good : Endpoints ws) (uniq : ws.Nodup) :
    ws = [] ∨ ws = ["@tx"] ∨ ws = ["@rx"] ∨ ws = ["@tx","@rx"] ∨ ws = ["@rx","@tx"] := by
  induction ws with
  | nil => simp
  | cons a xs ih =>
    simp only [Endpoints,List.forall_mem_cons] at good
    have tail := ih good.2 (List.nodup_cons.mp uniq).2
    rcases good.1 with rfl | rfl <;> rcases tail with rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem normal (good : Endpoints ws) (uniq : ws.Nodup) : ws.Perm (endpointWords (rights ws)) := by
  rcases combinations good uniq with rfl | rfl | rfl | rfl | rfl <;> first | exact .refl _ | exact .swap ..

private theorem from_perm {ws : List String} (p : ws.Perm (endpointWords ends)) : Endpoints ws ∧ ws.Nodup ∧ rights ws = ends := by
  have contains (w : String) : ws.contains w = (endpointWords ends).contains w := Bool.eq_iff_iff.mpr (by simp [p.mem_iff])
  have an (w : String) : w ∈ ws ↔ w ∈ endpointWords ends := p.mem_iff
  have nd := p.nodup_iff
  simp only [Endpoints,an,nd,rights,contains]
  obtain ⟨tx,rx⟩ := ends
  cases tx <;> cases rx <;> simp [endpointWords]

private theorem need_channel {ws : List String} (p : ws.Perm (endpointWords ends)) :
    (ws ≠ [] → Library.channel ∈ imports) ↔ channel imports ends := by
  have none_ : ws = [] ↔ endpointWords ends = [] := by
    constructor <;> intro h <;> rw [h] at p <;> simpa using p
  simp only [ne_eq,none_]
  obtain ⟨tx,rx⟩ := ends
  cases tx <;> cases rx <;> simp [endpointWords,channel]

theorem endpoints_iff (only : Only ws) : splitRights imports (pad ws) = .ok (slots,ends) ↔
    slots = [] ∧ ws.Perm (endpointWords ends) ∧ channel imports ends := by
  rw [declared only]
  constructor
  · rintro ⟨rfl,allowed,unique,scope,rfl⟩
    have ordered := normal allowed unique
    exact ⟨rfl,ordered,(need_channel ordered).mp scope⟩
  · rintro ⟨rfl,ordered,scope⟩
    obtain ⟨items,unique,eq⟩ := from_perm ordered
    exact ⟨rfl,items,unique,(need_channel ordered).mpr scope,eq.symm⟩

end ViveProofs.CoreSyntax.Protocol

