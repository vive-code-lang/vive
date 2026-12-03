-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.LocalUnits
import ViveProofs.Effects.Package.Collection.Declaration

/-! Only a ground, bodyless declaration of a registered shared
    callable is a prototype. The remaining declarations supply
    bodies and bindings for the ordinary physical linker. -/
namespace ViveProofs.Effects.Package.Prototypes
open Vive.Surface Vive.Surface.Package
open Prototype (candidate?)
open LocalUnits (defines)
open Std (HashMap)

def Candidate (m : Interface) (d : Decl) (f : FunctionDecl) :=
  d.value = .function f ∧ f.body = .signature ∧ f.typeParameters = #[] ∧ d.name.text ∈ m.members

theorem candidate_iff : candidate? m d = some f ↔ Candidate m d f := by
  constructor
  · intro hit
    unfold candidate? at hit
    split at hit <;> try contradiction
    rename_i g decl
    split at hit <;> try contradiction
    rename_i body
    unfold guard at hit
    split at hit <;> try contradiction
    rename_i valid
    have eq : g = f := Option.some.inj hit
    subst f
    simp [HashMap.mem_iff_contains] at valid
    exact ⟨decl,body,valid.1,HashMap.mem_iff_contains.mpr valid.2⟩
  · rintro ⟨val,body,ps,has⟩
    simp [candidate?,val,body,ps,HashMap.mem_iff_contains.mp has,guard]


def keep (m : Interface) (d : Decl) := (candidate? m d).isNone

def bodies (m : Interface) (u : ParsedModule) := {u with declarations := u.declarations.filter (keep m)}

theorem declaration_only (src : Candidate m d f) : ¬defines d := by
  obtain ⟨val,body,_⟩ := src
  cases f
  cases body
  simp [defines,val]

theorem selected (def_ : defines d) : keep m d := by
  unfold keep
  cases h : candidate? m d with
  | none => rfl
  | some f => exact (declaration_only (candidate_iff.mp h) def_).elim

theorem mem_body : d ∈ (bodies m u).declarations ↔ d ∈ u.declarations ∧ keep m d := by
  simp [bodies]

theorem filtered (hit : d ∈ u.declarations) (def_ : defines d) : d ∈ (bodies m u).declarations :=
  mem_body.mpr ⟨hit,selected def_⟩

def signature? (m : Interface) (path : String) (d : Decl) : Option Prototype := do
  let f ← candidate? m d
  let member ← (declaredMember path d f).toOption
  return ⟨m,path,member⟩

end ViveProofs.Effects.Package.Prototypes
