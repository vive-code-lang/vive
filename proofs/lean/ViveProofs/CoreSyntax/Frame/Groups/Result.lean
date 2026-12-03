-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Rename

/-! An exit lists just the selected live fields of each branded
    group, preserving source order and looking up their internal
    names. Explicit field tokens respect the visibility rule. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Frame Use spell)
open Vive.SourceSlots (Field)
open Vive.FrameCalls (Proc)
open Vive.Frontend.Layouts (MemberNames resultField renameField result)
open Vive.Source (Exit)
open Header (bind_iff)
open Layouts (Segments)

def spelled (ns : MemberNames) (f : Field) := binding ns f.name ++ ":" ++ kind f.kind

def projection (ns : MemberNames) (u : Use) := (u.frame.fields.filter (occupancy u)).map (spelled ns)

private theorem live_word (ok : Active u x) : spell u x = x.name ++ ":" ++ kind x.kind := by
  simp only [spell,List.contains_iff_mem,ok.1,if_true]
  cases k : x.kind
  · exact False.elim (ok.2 k)
  all_goals apply String.ext; simp [kind,k,Field.token]

private theorem selected_only (xs : List Field) (ok : ∀ x ∈ xs, Header.Name x.name) :
    ((xs.map (spell u)).filter (·.contains ':')).map (renameField ns) =
      (xs.filter (occupancy u)).map (spelled ns) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at ok
    have eq : (spell u x).contains ':' = occupancy u x := Bool.eq_iff_iff.mpr ((live_iff ok.1).trans occupancy_iff.symm)
    cases use_ : occupancy u x <;> simp [eq,use_,ih ok.2]
    rw [live_word (occupancy_iff.mp use_),rename_type ok.1]; rfl

theorem project (p : Proper (u : Use).frame) :
    ((tokens u).filter (·.contains ':')).map (renameField ns) = projection ns u := by
  change (((packed u).tokens.filter _).map _) = _
  rw [←packed_eq]
  exact selected_only u.frame.fields p.fields

theorem named_result (p : Proper f) (live : (s,ls) ∈ f.states) :
    projection ns ⟨f,ls⟩ = (f.fields.filter (fun x => ls.contains x.name)).map (spelled ns) := by
  unfold projection
  apply congrArg (List.map (spelled ns))
  apply List.filter_congr
  intro x mem
  apply Bool.eq_iff_iff.mpr
  rw [occupancy_iff,List.contains_iff_mem]
  exact ⟨And.left,fun h => ⟨h,p.active _ _ live x mem h⟩⟩

def Piece (fs : List Frame) (caller : Proc) (ns : MemberNames) (w : String) (ts : List String) :=
  (∃ u, Chosen fs w u ∧ Contains caller u.frame ∧ ts = projection ns u) ∨
  (¬marked '%' w ∧ Admissible fs caller w ∧ ts = [renamed ns w])

theorem result_field_iff (schemas : Collection ms fs) :
    resultField fs caller ns w = .ok ts ↔ Piece fs caller ns w ts := by
  have prefix_ : w.startsWith "%" ↔ marked '%' w := marked_iff
  have effective (u : Use) (c : Chosen fs w u) :
      (if w.startsWith "%" then (tokens u).filter (·.contains ':') else tokens u).map (renameField ns) = projection ns u := by
    rw [if_pos (prefix_.mpr c.marker),project (c.original schemas).1.ready.toProper]
  have individual (off : ¬marked '%' w) :
      (if w.startsWith "%" then [w].filter (·.contains ':') else [w]).map (renameField ns) = [renamed ns w] := by
    simp [prefix_,off,rename_eq]
  simp only [resultField,bind_iff,exit_part schemas,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨_,piece,e⟩
    rcases piece with ⟨u,sel,carry,rfl⟩ | ⟨off,allowed,rfl⟩
    · exact .inl ⟨u,sel,carry,e.symm.trans (effective u sel)⟩
    · exact .inr ⟨off,allowed,e.symm.trans (individual off)⟩
  · rintro (⟨u,sel,carry,rfl⟩ | ⟨off,allowed,rfl⟩)
    · exact ⟨_,.inl ⟨u,sel,carry,rfl⟩,effective u sel⟩
    · exact ⟨_,.inr ⟨off,allowed,rfl⟩,individual off⟩

def Output (fs : List Frame) (caller : Proc) (ns : MemberNames) (old revised : Exit) :=
  ∃ words, Segments (Piece fs caller ns) old.fields words ∧ revised = {old with fields := words}

theorem result_iff (schemas : Collection ms fs) : result fs caller ns old = .ok x ↔ Output fs caller ns old x := by
  have parts {ts} : old.fields.flatMapM (resultField fs caller ns) = .ok ts ↔ Segments (Piece fs caller ns) old.fields ts :=
    Segments.flatMapM_iff (fun _ _ => result_field_iff schemas)
  simp only [result,bind_iff,parts,pure,Except.pure,Except.ok.injEq,Output]
  simp only [eq_comm]

end ViveProofs.CoreSyntax.Schemas.Groups

