-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Member

/-! An exit lists just the selected live fields of each branded
    group, preserving source order and looking up their internal
    names. Explicit field tokens respect the visibility rule. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Frame Use)
open Vive.SourceSlots (Field)
open Vive.Frontend.Layouts (Layout)
open Vive.Frontend.Layouts (resultGroup result exitPart)
open Vive.Source (Exit)
open Header (bind_iff)
open Layouts (Segments)

def spelled (ns : Option String) (fr : Frame) (f : Field) := binding ns fr f.name

def projection (ns : Option String) (u : Use) := (u.frame.fields.filter (occupancy u)).map (spelled ns u.frame)

theorem project (ns : Option String) (u : Use) : resultGroup ns u = projection ns u := by
  rw [resultGroup,bind_slots,←List.filterMap_filter,List.filterMap_eq_map']
  exact congrArg _ (List.filter_congr fun _ mem => active_eq mem)

theorem named_result (p : Proper f) (live : (s,ls) ∈ f.states) :
    projection ns ⟨f,some ls⟩ = (f.fields.filter (fun x => ls.contains x.name)).map (spelled ns f) := by
  unfold projection
  apply congrArg (List.map (spelled ns f))
  apply List.filter_congr
  intro x mem
  apply Bool.eq_iff_iff.mpr
  simp only [occupancy,selectedNames,Option.getD_some,Bool.and_eq_true,List.contains_iff_mem,Option.isSome_iff_ne_none]
  exact ⟨And.left,fun h => ⟨h,p.active _ _ live x mem h⟩⟩

def Output (fs : List Frame) (caller : Layout) (ns : Option String) (old revised : Exit) :=
  ∃ words, Segments (ResultPart fs caller (projection ns)) old.fields words ∧ revised = {old with fields := words}

theorem result_iff (schemas : Collection ms fs) :
    result (exitPart fs caller width) old = .ok x ↔ Output fs caller (some caller.origin) old x := by
  have render : resultGroup (some caller.origin) = projection (some caller.origin) := funext (project _)
  simp only [result,bind_iff,exit_iff schemas,render,pure,Except.pure,Except.ok.injEq,Output]
  simp only [eq_comm]

end ViveProofs.CoreSyntax.Schemas.Groups

