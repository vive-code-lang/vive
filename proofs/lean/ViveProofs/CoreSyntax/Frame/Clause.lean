-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Start

/-! A frame clause exposes word fields or introduces a fresh
    state whose members are declared physical fields. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame clause)
open Header (Name identifier_iff bind_iff)

def Members (f : Frame) (ns : List String) := ns.Nodup ∧ ∀ x ∈ ns, x ∈ names f
def Words (f : Frame) (ns : List String) := ∀ x ∈ ns, ∃ s ∈ f.fields, s.name = x ∧ s.type = some "word"
def Representable (f : Frame) (ns : List String) := ∀ x ∈ f.fields, x.name ∈ ns → x.type ≠ none
def Different (f : Frame) (name : String) := name ≠ "empty" ∧ ∀ s ∈ f.states, s.1 ≠ name

inductive Clause (f : Frame) : List String → Frame → Prop where
  | expose (raw : Members f (f.exposed ++ ns)) (ok : Words f (f.exposed ++ ns)) :
    Clause f ("expose"::ns) {f with exposed := f.exposed ++ ns}
  | state (name_ : Name n) (raw : Members f ns) (live : Representable f ns) (fresh : Different f n) :
    Clause f ("state"::n::ns) {f with states := (n,ns)::f.states}

private theorem members {f : Frame} {u : Unit} :
    f.checkMembers ns words = .ok u ↔ Members f ns ∧ (words = true → Words f ns) := by
  cases u
  let allowed (s : Vive.SourceSlots.Field) := !words || s.type == some "word"
  let direct (n : String) := f.fields.any (fun s => s.name == n && allowed s)
  have indexed : (f.fields.filterMap fun s => if allowed s then some s.name else none).contains = direct := by
    funext n
    apply Bool.eq_iff_iff.mpr
    simp [direct,List.any_eq_true,List.mem_filterMap,and_left_comm,and_comm,and_assoc]
  have facts : ns.all direct = true ↔
      (∀ x ∈ ns, x ∈ names f) ∧ (words = true → Words f ns) := by
    cases words
    · simp [direct,allowed,names,List.all_eq_true,List.any_eq_true]
    · have inc (w : Words f ns) : ∀ x ∈ ns, x ∈ names f := by
        intro x hx
        obtain ⟨s,hs,e,_⟩ := w x hx
        exact List.mem_map.mpr ⟨s,hs,e⟩
      simp only [true_implies,and_iff_right_of_imp inc]
      simp [direct,allowed,Words,List.all_eq_true,List.any_eq_true]
  unfold Frame.checkMembers Members
  rw [and_assoc,←facts]
  dsimp only [allowed,direct] at indexed
  simp only [bind_iff,Vive.Identifier.distinct_iff,exists_const,Vive.Analysis.withMembers,indexed,ite_self]
  cases h : ns.all direct <;> dsimp only [direct,allowed] at h <;>
    cases ns.find? (fun n => !f.fields.any (·.name == n)) <;>
    simp [direct,allowed,h,pure,Except.pure,bind,Except.bind]

private theorem different : (name == "empty" || f.states.any (·.1 == name)) = false ↔ Different f name := by
  simp [Different]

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
      {f with states := (n,ns) :: f.states} = g := by
  unfold clause
  simp only [Vive.Analysis.withMembers,List.find?_filter,←Bool.and_eq_true,Bool.decide_eq_true]
  simp only [bind_iff,members,exists_const,←different,←realizable]
  cases f.fields.find? (fun x => x.type.isNone && ns.contains x.name) <;>
    cases n == "empty" || f.states.any (·.1 == n) <;>
    simp [bind_iff,pure,Except.pure]
  intro _
  have id_ : (∃ v, Vive.SourceSlots.identifier n = .ok v) ↔ Name n := by simp [identifier_iff]
  rw [←id_]
  cases Vive.SourceSlots.identifier n <;> simp [discard,Functor.mapConst,Functor.map,Except.map]

theorem clause_iff : clause f ws = .ok g ↔ Clause f ws g := by
  constructor
  · intro ok
    have shapes : (∃ ns, ws = "expose"::ns) ∨ ∃ n ns, ws = "state"::n::ns := by
      unfold clause at ok
      dsimp only at ok
      split at ok
      · exact .inl ⟨_,rfl⟩
      · exact .inr ⟨_,_,rfl⟩
      · cases ok
    rcases shapes with ⟨ns,rfl⟩ | ⟨n,ns,rfl⟩
    · obtain ⟨raw,valid,rfl⟩ := (expose ..).mp ok
      exact .expose raw valid
    · obtain ⟨name_,raw,live,valid,rfl⟩ := (state ..).mp ok
      exact .state name_ raw live valid
  · intro h
    cases h with
    | expose raw valid => exact (expose ..).mpr ⟨raw,valid,rfl⟩
    | state name_ raw live valid => exact (state ..).mpr ⟨name_,raw,live,valid,rfl⟩

end ViveProofs.CoreSyntax.Schemas

