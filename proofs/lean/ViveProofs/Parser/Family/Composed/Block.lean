-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Instances
import ViveProofs.Parser.Family.Block.Read

/-! A nested block is parsed relative to its parent's margin, then
    relocated to the original line and column. Its own body rows
    come from the parent's original text at the combined indent. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Surface.Frame.FamilyOutput (readBody relativeRows)
open Vive.Surface.Frame.FamilyBody (visible)
open Vive.Core.Result (bind_ok)

def relative (body : FamilyBody) := body.rows.map fun row => row.drop (min body.indent (FamilyBody.padding row))

def relocate (body : FamilyBody) (b : StaticBlock) : StaticBlock :=
  let part := b.body
  let indent := body.indent + part.indent
  ⟨b.family,{
    first := body.first+part.first,stop := body.first+part.stop,indent,
    workers := .mk fun _ => body.workers.get.extract part.first part.stop,
    rows := (body.rows.extract part.first part.stop).map (visible indent)}⟩

def Child (body : FamilyBody) (first : Nat) (f : Vive.Surface.Frame.Family) (sub : StaticBlock) :=
  ∃ part, Body (relative body) first part ∧ relocate body ⟨f,part⟩ = sub

theorem located {r : Except String α} : r.mapError f = .ok x ↔ r = .ok x := by cases r <;> simp [Except.mapError]

def nested (path : String) (body : FamilyBody) (lines : Thunk (Array String))
    (first : Nat) (f : Vive.Surface.Frame.Family) : Except String StaticBlock := do
  return ⟨f,← readBody path body lines first⟩

theorem nested_iff : nested path body (relativeRows body) first f = .ok sub ↔ Child body first f sub := by
  constructor
  · intro h
    obtain ⟨block,found,eq⟩ := bind_ok h
    obtain ⟨part,ok,moved⟩ := bind_ok found
    cases Except.ok.inj moved
    exact ⟨part,Body.read_iff.mp (located.mp ok),Except.ok.inj eq⟩
  · rintro ⟨part,ok,rfl⟩
    have read := (Body.read_iff (path:=path)).mpr ok
    unfold relative at read
    simp only [nested,readBody,relativeRows, Thunk.get, read,Except.mapError,bind,Except.bind]
    rfl

theorem Child.bounds (h : Child body first f b) :
    body.first+first = b.body.first ∧ b.body.first < b.body.stop ∧ b.body.stop ≤ body.first + body.rows.size ∧
      b.body.rows.size = b.body.stop - b.body.first := by
  obtain ⟨s,read,rfl⟩ := h
  obtain ⟨a,b_,c⟩ := read.bounds
  simp only [relative,Array.size_map] at c
  simp only [relocate,Array.size_map,Array.size_extract_of_le c]
  omega

theorem Child.member (h : Child body first f b) (item : j < b.body.rows.size) :
    ∃ h : b.body.first - body.first + j < body.rows.size,
      b.body.rows[j] = visible b.body.indent body.rows[b.body.first-body.first+j] := by
  obtain ⟨begin_,_,stop,size⟩ := h.bounds
  refine ⟨by omega,?_⟩
  obtain ⟨_,_,rfl⟩ := h
  simp [relocate,Nat.add_sub_cancel_left]

/-- Each child row keeps all of its worker sites and their conditions.
    The parent may omit trailing rows with no sites. -/
theorem Child.workers (h : Child body first f b) (item : j < b.body.rows.size) :
    b.body.workers.get[j]? = body.workers.get[first+j]? := by
  obtain ⟨part,read,rfl⟩ := h
  simp only [relocate,Array.size_map,Array.size_extract] at item
  change (body.workers.get.extract part.first part.stop)[j]? = body.workers.get[first+j]?
  rw [←read.bounds.1,Array.getElem?_extract]
  split
  · rfl
  · exact (getElem?_neg _ _ (by omega)).symm

end Composed

end ViveProofs.Parser.Family
