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
open Vive.Surface.Frame.FamilyOutput (nested)
open Vive.Surface.Frame.FamilyBody (visible)
open Vive.Core.Result (bind_ok)

def relative (body : FamilyBody) := body.rows.map (·.drop body.indent)

def relocate (body : FamilyBody) (b : StaticBlock) : StaticBlock :=
  let part := b.body
  let indent := body.indent + part.indent
  ⟨b.family,{
    first := body.first+part.first,stop := body.first+part.stop,indent,
    rows := (body.rows.extract part.first part.stop).map (visible indent)}⟩

def Child (codes : Codes) (path : String) (body : FamilyBody) (env : ScopeMap) (i : Nat) (sub : StaticBlock) :=
  ∃ b, Block path (relative body) i b (some {codes, collection := fun k => env.getD k k}) ∧ relocate body b = sub

theorem located {r : Except String α} : r.mapError f = .ok x ↔ r = .ok x := by cases r <;> simp [Except.mapError]

theorem nested_iff (live : i < body.rows.size) : nested codes path body env i = .ok sub ↔ Child codes path body env i sub := by
  have hi : i < (relative body).size := by simpa [relative] using live
  constructor
  · intro h
    obtain ⟨b,ok,eq⟩ := bind_ok h
    exact ⟨b,(Block.read_iff hi).mp (located.mp ok),Except.ok.inj eq⟩
  · rintro ⟨b,ok,rfl⟩
    have read := (Block.read_iff hi).mpr ok
    unfold relative at read
    simp only [nested,Vive.Surface.Frame.Family.Scope.inRows,read,Except.mapError,bind,Except.bind]
    rfl

theorem Child.bounds (h : Child codes path body env i b) (live : i < body.rows.size) :
    body.first+i < b.body.first ∧ b.body.first < b.body.stop ∧ b.body.stop ≤ body.first + body.rows.size ∧
      b.body.rows.size = b.body.stop - b.body.first := by
  obtain ⟨s,read,rfl⟩ := h
  obtain ⟨a,b_,c⟩ := read.bounds (by simpa [relative] using live)
  simp only [relative,Array.size_map] at c
  simp only [relocate,Array.size_map,Array.size_extract_of_le c]
  omega

theorem Child.member (h : Child codes path body env i b) (live : i < body.rows.size) (item : j < b.body.rows.size) :
    ∃ h : b.body.first - body.first + j < body.rows.size,
      b.body.rows[j] = visible b.body.indent body.rows[b.body.first-body.first+j] := by
  obtain ⟨begin_,_,stop,size⟩ := h.bounds live
  refine ⟨by omega,?_⟩
  obtain ⟨_,_,rfl⟩ := h
  simp [relocate,Nat.add_sub_cancel_left]

end Composed

end ViveProofs.Parser.Family
