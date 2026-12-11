-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Nominal.Payload
import ViveProofs.CoreSyntax.Physical.Nominal.Sections

/-! The complete alternative list preserves its tags and payloads
    in declaration order. A single leading equals sign is optional. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Core (TypeScope)
open Vive.Frontend (RecordSource)
open Vive.Frontend.RecordSource (Arm readArms)
open Vive.Frontend.RecordSource.readArms (gather)
open Vive.Core.Syntax.Variants (typedArm)
open Types (Each)

def initial : List String → List String
  | "=" :: ws => ws
  | ws => ws

private theorem initial_eq (ws : List String) : (if ws.head? == some "=" then ws.drop 1 else ws) = initial ws := by
  cases ws with
  | nil => rfl
  | cons x xs => by_cases same : x = "=" <;> simp [initial,same]

def Unique (arms : List Arm) := (arms.map Prod.fst).Nodup
private def Free (tags : Std.HashSet String) (arms : List Arm) := ∀ a ∈ arms, a.1 ∉ tags

private theorem next : Unique (a :: arms) ∧ Free tags (a :: arms) ↔
    a.1 ∉ tags ∧ Unique arms ∧ Free (tags.insert a.1) arms := by
  simp only [Unique,List.map_cons,List.nodup_cons,Free,List.forall_mem_cons,Std.HashSet.mem_insert,beq_iff_eq,not_or]
  constructor
  · rintro ⟨⟨fresh,nd⟩,ok,free⟩
    exact ⟨ok,nd,fun x m => ⟨fun e => fresh (List.mem_map.mpr ⟨x,m,e.symm⟩),free x m⟩⟩
  · rintro ⟨ok,nd,free⟩
    refine ⟨⟨?_,nd⟩,ok,fun x m => (free x m).2⟩
    intro mem
    obtain ⟨x,m,e⟩ := List.mem_map.mp mem
    exact (free x m).1 e.symm

private theorem scan (scope : TypeScope) : gather scope.resolve raw parts tags rev = .ok output ↔
    ∃ arms, Each (Case scope raw) parts arms ∧ Unique arms ∧ Free tags arms ∧ output = rev.reverse ++ arms := by
  induction parts generalizing tags rev with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨[],.nil,by simp [Unique,Free]⟩
    · rintro ⟨_,h,_,_,rfl⟩; cases h; simp [gather,pure,Except.pure]
  | cons part more ih =>
    rw [gather,Header.bind_iff]
    simp only [arm_iff,ih]
    constructor
    · rintro ⟨a,⟨fresh,arm⟩,arms,tail,unique,free,eq⟩
      obtain ⟨all,sep⟩ := (next (a := a)).mpr ⟨fresh,unique,free⟩
      exact ⟨a::arms,.cons arm tail,all,sep,by simpa using eq⟩
    · rintro ⟨_,h,all,sep,eq⟩
      cases h with
      | @cons _ a _ arms arm tail =>
        obtain ⟨fresh,unique,free⟩ := next.mp ⟨all,sep⟩
        exact ⟨a,⟨fresh,arm⟩,arms,tail,unique,free,by simpa using eq⟩

def Cases (scope : TypeScope) (raw : RecordSource) (words : List String) (arms : List Arm) :=
  ∃ parts, Sections (initial words) parts ∧ Each (Case scope raw) (parts.map typedArm) arms ∧ Unique arms

theorem cases_iff (scope : TypeScope) : readArms scope.resolve raw words = .ok arms ↔ Cases scope raw words arms := by
  rw [readArms,Vive.Core.Syntax.Variants.declaredArms,initial_eq]
  simp [scan,Free,Cases,←sections_iff]

theorem Cases.nonempty (h : Cases scope raw ws arms) : arms ≠ [] := by
  obtain ⟨parts,split,rows,_⟩ := h
  rintro rfl
  cases parts with
  | nil => exact split.atLeastOne rfl
  | cons => cases rows

end ViveProofs.CoreSyntax.Physical.Nominal
