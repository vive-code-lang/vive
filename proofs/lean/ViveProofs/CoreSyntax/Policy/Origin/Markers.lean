-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Sites

/-! The positions of source restrictions in an emitted worker,
    and of checked applications that submit a restriction to the
    safety analysis. Elaboration can move a call to a later PC. -/
namespace ViveProofs.CoreSyntax.Policy.Origin
open Vive.Core
open Requirements (Application)
open Effects (Permit)
open Inventory (Limited)

structure Marker where
  pc : Nat
  line : Line
  permits : List Permit

def Pending (p : Proc) (x : Marker) := p.body[x.pc]? = some x.line ∧ x.line.effectLimit = some x.permits

def marker? (p : Proc) (pc : Nat) : Option Marker := do
  let ln ← p.body[pc]?
  return ⟨pc,ln,← ln.effectLimit⟩

theorem marker_iff : marker? p i = some x ↔ i = x.pc ∧ Pending p x := by
  constructor
  · unfold marker?
    intro h
    obtain ⟨ln,at_,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨ps,per,h⟩ := Option.bind_eq_some.mp h
    cases h; exact ⟨rfl,at_,per⟩
  · rintro ⟨rfl,at_,per⟩
    simp [marker?,at_,per]

def markers (p : Proc) := (List.range p.body.size).filterMap (marker? p)

theorem markers_iff : m ∈ markers p ↔ Pending p m := by
  simp only [markers,List.mem_filterMap,List.mem_range,marker_iff]
  constructor
  · rintro ⟨_,_,_,h⟩; exact h
  · intro h; exact ⟨m.pc,(Array.getElem?_eq_some_iff.mp h.1).1,rfl,h⟩

structure Issue where
  src : Marker
  app : Application
  places : List Nat

def Issued (q : CheckedProc) (t : Issue) :=
  Pending q.decl t.src ∧ ∃ windows y n, q.code[t.src.pc]? = some (.step (.call t.app.name t.app.types t.places windows) y n)

theorem Issued.limited (h : Issued q t) : Limited q t.src.pc t.src.line t.app t.src.permits :=
  ⟨h.1.1,h.1.2,t.places,h.2⟩

def issue? (q : CheckedProc) (pc : Nat) : Option Issue := do
  let m ← marker? q.decl pc
  let .step (.call name ts args _) _ _ ← q.code[pc]? | none
  return ⟨m,⟨name,ts⟩,args⟩

theorem issue_iff : issue? q i = some t ↔ i = t.src.pc ∧ Issued q t := by
  constructor
  · unfold issue?
    intro h
    obtain ⟨m,read,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨rfl,src⟩ := marker_iff.mp read
    obtain ⟨_,site,h⟩ := Option.bind_eq_some.mp h
    split at h <;> cases h
    exact ⟨rfl,src,_,_,_,site⟩
  · rintro ⟨rfl,src,ws,y,n,site⟩
    simp [issue?,marker_iff.mpr ⟨rfl,src⟩,site]

def issues (q : CheckedProc) := (List.range q.code.size).filterMap (issue? q)

theorem issues_iff : t ∈ issues q ↔ Issued q t := by
  simp only [issues,List.mem_filterMap,List.mem_range,issue_iff]
  constructor
  · rintro ⟨_,_,_,h⟩; exact h
  · intro h
    obtain ⟨_,_,_,at_⟩ := h.2
    exact ⟨t.src.pc,(Array.getElem?_eq_some_iff.mp at_).1,rfl,h⟩

end ViveProofs.CoreSyntax.Policy.Origin
