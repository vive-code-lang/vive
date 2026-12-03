-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Start

/-! A frame clause exposes word fields or introduces a fresh
    state whose members are declared physical fields. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame clause)
open Header (Name identifier_iff bind_iff)

def Members (f : Frame) (ns : List String) := ns.Nodup ∧ ∀ x ∈ ns, x ∈ names f
def Words (f : Frame) (ns : List String) := ∀ x ∈ ns, ∃ s ∈ f.fields, s.name = x ∧ s.kind = .word
def Representable (f : Frame) (ns : List String) := ∀ x ∈ f.fields, x.name ∈ ns → x.kind ≠ .vacant
def Different (f : Frame) (name : String) := name ≠ "empty" ∧ ∀ s ∈ f.states, s.1 ≠ name

inductive Clause (f : Frame) : List String → Frame → Prop where
  | expose (raw : Members f (f.exposed ++ ns)) (ok : Words f (f.exposed ++ ns)) :
    Clause f ("expose"::ns) {f with exposed := f.exposed ++ ns}
  | state (name_ : Name n) (raw : Members f ns) (live : Representable f ns) (fresh : Different f n) :
    Clause f ("state"::n::ns) {f with states := (n,ns)::f.states}

private theorem members : (Vive.allDistinct ns && ns.all (fun n => f.fields.any (·.name == n))) ↔ Members f ns := by
  simp [allDistinct_iff,Members,names,List.all_eq_true,List.any_eq_true]

private theorem exposes {ns : List String} : ns.all (fun n => f.fields.any (fun x => x.name == n && x.kind == .word)) ↔ Words f ns := by
  simp [Words,List.all_eq_true,List.any_eq_true]

private theorem different : (name == "empty" || f.states.any (·.1 == name)) = false ↔ Different f name := by
  simp [Different]

private theorem expose (f : Frame) (ns : List String) :
    clause f ("expose" :: ns) = .ok g ↔ Members f (f.exposed ++ ns) ∧ Words f (f.exposed ++ ns) ∧
      {f with exposed := f.exposed ++ ns} = g := by
  unfold clause
  simp only [←members,←exposes]
  generalize f.exposed ++ ns = fields
  cases Vive.allDistinct fields && fields.all (fun n => f.fields.any (·.name == n)) <;>
    cases fields.all (fun n => f.fields.any (fun s => s.name == n && s.kind == .word)) <;>
    simp [pure,Except.pure,bind,Except.bind]

private theorem realizable (f : Frame) (ns : List String) :
    f.fields.find? (fun x => ns.contains x.name && x.kind == .vacant) = none ↔ Representable f ns := by
  simp [Representable,List.find?_eq_none]

private theorem state (f : Frame) (n : String) (ns : List String) :
    clause f ("state" :: n :: ns) = .ok g ↔ Name n ∧ Members f ns ∧ Representable f ns ∧ Different f n ∧
      {f with states := (n,ns) :: f.states} = g := by
  unfold clause
  simp only [←members,←different,←realizable]
  cases f.fields.find? (fun x => ns.contains x.name && x.kind == .vacant) <;>
    cases Vive.allDistinct ns && ns.all (fun n => f.fields.any (·.name == n)) <;>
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

