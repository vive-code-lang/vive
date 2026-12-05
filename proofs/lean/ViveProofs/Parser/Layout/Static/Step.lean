-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Copies

/-! Expose the successful step at a cursor separately from the
    remainder of the walk. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (walk scope Directive Region Level region)

def resume (codes : Frame.Family.Scope) (path : String) (ts : Array Token) (i : Nat) (levels : List Level)
    (acc : Array Token) (first : Nat) (body : Region) : Directive → Except String (Array Token)
  | .condition true => walk codes path ts first (child ts i levels body) acc
  | .condition false => walk codes path ts body.stop (scope ts i levels) acc
  | .family f => do
    let next ← f.rows.foldlM (copy codes path (pattern ts i levels f first body)) acc
    walk codes path ts body.stop (scope ts i levels) next

private def ordinary (ts : Array Token) (i : Nat) :=
  ts[i]!.text != "static" || !["for","expand","if"].contains ts[i+1]!.text

private theorem ordinary_iff : ordinary ts i ↔ ¬At ts i := by
  by_cases key : ts[i]!.text = "static" <;> simp [ordinary,At,key]

private theorem unpack (codes path ts i levels acc) :
    walk codes path ts i levels acc =
      if ts.size ≤ i+1 then .ok (acc.push ts.back!)
      else if ordinary ts i then walk codes path ts (i+1) (scope ts i levels) (acc.push (anchor ts i levels))
      else (do
        let (kind,first) ← Frame.Logical.Static.read codes path ts i
        let body ← region path ts ts[i]! first
        resume codes path ts i levels acc first body kind) := by
  rw [Vive.Surface.Frame.Logical.Static.walk.eq_1]
  simp only [pure_bind]
  rfl

theorem finish (stop : ts.size ≤ i+1) :
    walk codes path ts i levels acc = .ok (acc.push ts.back!) := by rw [unpack,if_pos stop]

theorem plain (live : i+1 < ts.size) (no : ¬At ts i) :
    walk codes path ts i levels acc = walk codes path ts (i+1) (scope ts i levels) (acc.push (anchor ts i levels)) := by
  rw [unpack,if_neg (Nat.not_le.mpr live),if_pos (ordinary_iff.mpr no)]

theorem command (live : i+1 < ts.size) (at_ : At ts i) :
    walk codes path ts i levels acc = (do
      let (kind,first) ← Frame.Logical.Static.read codes path ts i
      let body ← region path ts ts[i]! first
      resume codes path ts i levels acc first body kind) := by
  have cmd : ¬ordinary ts i := fun yes => ordinary_iff.mp yes at_
  rw [unpack,if_neg (Nat.not_le.mpr live),if_neg cmd]

theorem perform (live : i+1 < ts.size) (at_ : At ts i) :
    walk codes path ts i levels acc = .ok out ↔
      ∃ kind first body, Selected codes path ts i kind first body ∧ resume codes path ts i levels acc first body kind = .ok out := by
  rw [command live at_,bind_result]
  constructor
  · rintro ⟨⟨kind,first⟩,head,tail⟩
    obtain ⟨body,area,more⟩ := (bind_result _ _).mp tail
    exact ⟨_,_,_,⟨live,at_,header_iff.mp head,region_iff.mp area⟩,more⟩
  · rintro ⟨kind,first,body,s,more⟩
    exact ⟨(kind,first),header_iff.mpr s.header,(bind_result _ _).mpr ⟨body,region_iff.mpr s.interval,more⟩⟩

theorem Selected.resume (h : Selected codes path ts i kind first body)
    (start : resume codes path ts i levels acc first body kind = .ok out) :
    walk codes path ts i levels acc = .ok out :=
  (perform h.live h.directive).mpr ⟨kind,first,body,h,start⟩

end ViveProofs.Parser.Layout.Static
