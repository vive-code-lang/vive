-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Payload

/-! A collection step adds exactly the required payload of a public
    numeric declaration. The document index shared between steps
    always refers to this file's original text. -/

namespace ViveProofs.Inference.Package.Archive

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Interface SourceScheme)
open Authoring (Document)
open Vive.Core.Result (bind_ok)

abbrev State := Interface × Option Document

def Cached (text : String) (s : State) := ∀ doc, s.2 = some doc → doc = Document.ofString text

def Wanted (body : Bool) (d : Decl) :=
  body = true ∧ d.isPublic = true ∧ ∃ fn, d.value = .function fn ∧ fn.typeParameters ≠ #[]

def Posted (src : ParsedModule) (path : String) (body : Bool) (text : String) (d : Decl) (k : String) (t : SourceScheme) :=
  Wanted body d ∧ d.name.text = k ∧ Payload path (Document.ofString text) src d t

inductive Update (src : ParsedModule) (path : String) (body : Bool) (text : String) (s : State) (d : Decl) (z : State) : Prop
  | keep (other : ¬Wanted body d) (table : z.1.schemes = s.1.schemes) (cache : z.2 = s.2)
  | publish (wanted : Wanted body d) (t : SourceScheme) (valid : Payload path (Document.ofString text) src d t)
      (fresh : d.name.text ∉ s.1.schemes) (table : z.1.schemes = s.1.schemes.insert d.name.text t)
      (cache : z.2 = some (Document.ofString text))

theorem Update.cached (h : Update src path body text s d z) (before : Cached text s) : Cached text z := by
  cases h <;> simp_all [Cached]
  exact before

private theorem note (m : Interface) (k path site pub) :
    (m.noteProcedure k path site pub).schemes = m.schemes := by unfold Interface.noteProcedure; split <;> rfl

private theorem member (h : Interface.insertMember m f = .ok n) : n.schemes = m.schemes := by
  unfold Interface.insertMember at h
  split at h <;> try contradiction
  cases h; rfl

theorem read_step (h : Interface.collectDeclaration src path body text s d = .ok z)
    (cached : Cached text s) : Update src path body text s d z := by
  obtain ⟨m,doc⟩ := s
  unfold Interface.collectDeclaration at h
  cases val : d.value <;> simp only [val] at h
  case function f =>
    have eq := note m d.name.text path d.name.toSite (!d.isPublic)
    split at h <;> rename_i notShared
    · cases h
      refine .keep ?_ eq rfl
      simp at notShared
      simp [Wanted,notShared.2]
    simp only [pure_bind] at h
    split at h <;> rename_i generic
    · split at h <;> try contradiction
      rename_i source
      split at h <;> try contradiction
      rename_i available
      try simp only [pure_bind] at h
      have needs : Wanted body d := by
        simp only [Bool.and_eq_true] at source
        exact ⟨source.1,by simpa [source.1] using notShared,f,val,by simpa using generic⟩
      have fresh : d.name.text ∉ m.schemes := by
        simp only [Bool.or_eq_true,not_or,eq,← Std.HashMap.mem_iff_contains] at available
        exact available.1.1.1.1
      obtain ⟨t,read,finished⟩ := bind_ok h
      clear h
      cases finished
      cases doc with
      | none => exact .publish needs t ((payload_iff ..).mp read) fresh (by rw [eq]) rfl
      | some doc =>
        have origin := cached doc rfl
        subst doc
        exact .publish needs t ((payload_iff ..).mp read) fresh (by rw [eq]) rfl
    have other : ¬Wanted body d := by simp at generic; simp [Wanted,val,generic]
    repeat' first
      | split at h
      | contradiction
      | (cases h;exact .keep other eq rfl)
      | (obtain ⟨_,_,h⟩ := bind_ok h
         obtain ⟨_,added,done_⟩ := bind_ok h
         cases done_
         exact .keep other ((member added).trans eq) rfl)
  all_goals
    have other : ¬Wanted body d := by simp [Wanted,val]
    repeat' first | split at h | contradiction | (cases h; exact .keep other rfl rfl)

theorem Update.available (h : Update src path body text s d z) (ok : Wanted body d) :
    ∃ t, Posted src path body text d d.name.text t := by
  cases h with
  | keep no => contradiction
  | publish _ t valid => exact ⟨t,ok,rfl,valid⟩

theorem Update.lookup (h : Update src path body text s d z) (k : String) (t : SourceScheme) :
    z.1.schemes[k]? = some t ↔ s.1.schemes[k]? = some t ∨ Posted src path body text d k t := by
  cases h with
  | keep no eq => simp [eq,Posted,no]
  | publish want p valid fresh eq =>
    rw [eq,Std.HashMap.getElem?_insert]
    by_cases key : d.name.text = k
    · subst k
      simp only [beq_self_eq_true, ↓reduceIte,Option.some.injEq, Std.HashMap.getElem?_eq_none fresh,Posted,want,
        true_and,reduceCtorEq,false_or]
      rw [←payload_iff, (payload_iff ..).mpr valid]
      simp
    · simp [key,Posted]

end ViveProofs.Inference.Package.Archive
