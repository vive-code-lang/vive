-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.SliceGroup
import ViveProofs.Diagnostics.Signatures.Resident

/-! Every explicit fault in an exclusive-slice program belongs to one of the original workers. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ExclusiveSlices

private theorem groups {ps : List Proc} {why : Proc → String → String}
    (ok : ps.mapM (fun d => (lowerProc records scope ids targets n pairs bound d).mapError (why d)) = .ok gs) :
    Links ps (gs.flatMap Group.members) := by
  intro p mem
  obtain ⟨g,from_,one⟩ := List.mem_flatMap.mp mem
  obtain ⟨d,parent,read⟩ := Result.mapM_produced ok from_
  cases h : lowerProc records scope ids targets n pairs bound d <;> simp [h,Except.mapError] at read
  obtain ⟨kept,extras⟩ := group (read ▸ h)
  rcases List.mem_cons.mp one with rfl | wrapper
  · exact .derived d parent kept
  · exact Links.ordinary extras _ wrapper

private theorem ops (useSwap : Bool) (edits_ : List Proc) (a b : Proc)
    (origin : edits_.all wide) (first : wide a) (second : wide b) :
    (a :: ((if useSwap then [b] else []) ++ edits_)).all wide := by
  cases useSwap <;> simp [first,second,origin]

private theorem package (ds : List Proc) (name : String) (valid : ds.all wide) :
    (if name.isEmpty then ds else ds.map fun d =>
      if d.origin == "<mutslice>" then {d with origin := name ++ "/<mutslice>"} else d).all wide := by
  split
  · exact valid
  rw [List.all_eq_true]
  intro d mem
  obtain ⟨_,old,rfl⟩ := List.mem_map.mp mem
  have original := List.all_eq_true.mp valid _ old
  split <;> exact original

theorem slices (ok : ExclusiveSlices.lower p hs es name keep = .ok (out,workers,authored,rs)) :
    Links p.procs out.procs := by
  simp only [ExclusiveSlices.lower,pure_bind] at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨⟨_,_⟩,edit,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,made,ok⟩ := Result.bind_ok ok
    have inputs := groups made
    have extras := edits edit
    cases Except.ok.inj ok
    refine Links.append.mpr ⟨.ordinary ?_,inputs⟩
    apply package _ name
    exact ops _ _ _ _ extras rfl rfl
  · cases Except.ok.inj ok
    exact Links.refl _

end ViveProofs.Diagnostics.Signatures
