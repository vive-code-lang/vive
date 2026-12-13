-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Member

/-! An exit lists just the selected live fields of each branded
    group, preserving source order and looking up their internal
    names. Explicit field tokens respect the visibility rule. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Frame Use)
open Vive.SourceSlots (Field)
open Vive.FrameCalls (Proc)
open Vive.Frontend.Layouts (MemberNames resultField resultGroup result)
open Vive.Source (Exit)
open Header (bind_iff)
open Layouts (Segments)

def spelled (ns : MemberNames) (f : Field) := binding ns f.name ++ ":" ++ kind f.kind

def projection (ns : MemberNames) (u : Use) := (u.frame.fields.filter (occupancy u)).map (spelled ns)

theorem project (ns : MemberNames) (u : Use) : resultGroup ns u = projection ns u := by
  unfold resultGroup projection
  change (u.frame.fields.filter (occupancy u)).map _ = _
  apply List.map_congr_left
  intro x mem
  have live := (occupancy_iff.mp (List.mem_filter.mp mem).2).2
  cases k : x.kind
  · exact False.elim (live k)
  all_goals apply String.ext; simp [spelled,binding,MemberNames.physical,kind,k,Field.token]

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
  (¬marked '%' w ∧ Admissible fs caller w ∧ ts = [w])

theorem result_field_iff (schemas : Collection ms fs) :
    resultField fs caller ns w = .ok ts ↔ Piece fs caller ns w ts := by
  by_cases h : marked '%' w
  · simp only [resultField,group_render schemas h,project,Piece,h,not_true_eq_false,false_and,or_false]
  · have no (u) : ¬Chosen fs w u := fun sel => h sel.marker
    simp [resultField,ordinary_exit schemas h,Piece,no,h]

def Output (fs : List Frame) (caller : Proc) (ns : MemberNames) (old revised : Exit) :=
  ∃ words, Segments (Piece fs caller ns) old.fields words ∧ revised = {old with fields := words}

theorem result_iff (schemas : Collection ms fs) : result fs caller ns old = .ok x ↔ Output fs caller ns old x := by
  have parts {ts} : old.fields.flatMapM (resultField fs caller ns) = .ok ts ↔ Segments (Piece fs caller ns) old.fields ts :=
    Segments.flatMapM_iff (fun _ _ => result_field_iff schemas)
  simp only [result,bind_iff,parts,pure,Except.pure,Except.ok.injEq,Output]
  simp only [eq_comm]

end ViveProofs.CoreSyntax.Schemas.Groups

