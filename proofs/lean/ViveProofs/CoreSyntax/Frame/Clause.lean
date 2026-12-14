-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Start

/-! A frame clause exposes word fields or introduces a fresh
    state whose members are declared physical fields. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame clause Inventory inventory)
open Vive.Analysis (withMembers)
open Header (Name identifier_iff bind_iff)

def Members (f : Frame) (ns : List String) := ns.Nodup ∧ ∀ x ∈ ns, x ∈ names f
def Words (f : Frame) (ns : List String) := ∀ x ∈ ns, ∃ s ∈ f.fields, s.name = x ∧ s.type = some "word"
def Representable (f : Frame) (ns : List String) := ∀ x ∈ f.fields, x.name ∈ ns → x.type ≠ none
def Different (f : Frame) (name : String) := name ≠ "empty" ∧ ∀ s ∈ f.states, s.1 ≠ name

inductive Clause (f : Frame) : List String → Frame → Prop where
  | expose (raw : Members f (f.exposed ++ ns)) (ok : Words f (f.exposed ++ ns)) :
    Clause f ("expose"::ns) {f with exposed := f.exposed ++ ns}
  | state (name_ : Name n) (raw : Members f ns) (live : Representable f ns) (fresh : Different f n) :
    Clause f ("state"::n::ns) (f.addState n ns)

private theorem keys (read : (String → Bool) → Inventory) : inventory.keys fs count p read =
    read (fun n => fs.any fun s => s.name == n && p s) := by
  unfold inventory.keys withMembers
  split
  · rfl
  · apply congrArg read
    funext n
    rw [Bool.eq_iff_iff]
    simp [List.any_eq_true,and_comm]

theorem inventory_eq : inventory fs uses = inventory fs := by
  simp only [inventory,keys]

private theorem members {f : Frame} {u : Unit} :
    (inventory f.fields).check f.name ns words = .ok u ↔ Members f ns ∧ (words = true → Words f ns) := by
  cases u
  cases words <;>
    simp [Inventory.check,bind_iff,Vive.Identifier.distinct_iff,inventory,keys,Members,names,Words,
      List.all_eq_true,pure,Except.pure,and_assoc]
  intro _ ok n hn
  obtain ⟨s,hs,e,_⟩ := ok n hn
  exact ⟨s,hs,e⟩

private theorem different : (name == "empty" || (f.state? name).isSome) = false ↔ Different f name := by
  simp [Different,f.lookup_state,List.lookup_isSome_iff,eq_comm (a := name)]

private theorem expose (f : Frame) (ns : List String) :
    clause f ("expose" :: ns) = .ok g ↔ Members f (f.exposed ++ ns) ∧ Words f (f.exposed ++ ns) ∧
      {f with exposed := f.exposed ++ ns} = g := by
  simp [clause,bind_iff,members,pure,Except.pure,and_assoc]

private theorem realizable (f : Frame) (ns : List String) :
    f.fields.find? (fun x => x.type.isNone && ns.contains x.name) = none ↔ Representable f ns := by
  simp [Representable,List.find?_eq_none]
  constructor <;> exact fun h x f a b => h x f b a

private theorem state (f : Frame) (n : String) (ns : List String) :
    clause f ("state" :: n :: ns) = .ok g ↔ Name n ∧ Members f ns ∧ Representable f ns ∧ Different f n ∧
      f.addState n ns = g := by
  unfold clause
  have vacant : (inventory f.fields).vacant = f.fields.filter (·.type.isNone) := rfl
  simp only [vacant,withMembers,List.find?_filter,←Bool.and_eq_true,Bool.decide_eq_true]
  simp only [bind_iff,members,exists_const,←different,←realizable]
  cases f.fields.find? (fun x => x.type.isNone && ns.contains x.name) <;>
    cases n == "empty" || (f.state? n).isSome <;>
    simp [bind_iff,identifier_iff,pure,Except.pure]

theorem clause_iff : clause f ws = .ok g ↔ Clause f ws g := by
  constructor
  · intro ok
    have admitted := ok
    unfold clause at admitted
    dsimp only at admitted
    split at admitted
    · obtain ⟨raw,valid,rfl⟩ := (expose ..).mp ok
      exact .expose raw valid
    · obtain ⟨name_,raw,live,valid,rfl⟩ := (state ..).mp ok
      exact .state name_ raw live valid
    · cases admitted
  · intro h
    cases h with
    | expose raw valid => exact (expose ..).mpr ⟨raw,valid,rfl⟩
    | state name_ raw live valid => exact (state ..).mpr ⟨name_,raw,live,valid,rfl⟩

end ViveProofs.CoreSyntax.Schemas

