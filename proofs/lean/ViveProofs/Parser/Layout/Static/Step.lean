-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Copies

/-! Expose the successful step at a cursor separately from the
    remainder of the walk. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (scope boundInputs issuedNames Directive Region Level area choose)

theorem start (codes path ts) :
    expand pending codes path ts =
      let selected := boundInputs pending codes ts
      if selected.2.any (·.text == "static") then walk selected.1 codes path selected.2 0 [] #[] else
        (issuedNames selected.1 codes path selected.2 0 selected.2.size).map fun _ => selected.2 := by
  rw [expand,Vive.Surface.Frame.Logical.Static.expandWith.eq_def]
  rfl

theorem choose_iff : choose path head i levels test = .ok b ↔ Choice head i levels test b := by
  cases test <;> simp [choose,Choice,otherwise_iff,Option.bind_eq_some]

def resume (pending : Outer) (codes : Frame.Family.Scope) (path : String) (ts : Array Token) (i : Nat) (levels : List Level)
    (acc : Array Token) (first : Nat) (body : Region) : Directive → Except String (Array Token)
  | .condition test => do
    let enabled ← choose path ts[i]! i levels test
    walk pending codes path ts (if enabled then first else body.stop) (child ts i levels body test) acc
  | .family f => do
    let next ← f.rows.toList.zipIdx.foldlM (copy codes path (pattern pending ts i levels f first body codes)) acc
    walk pending codes path ts body.stop (scope i levels) next

private def ordinary (ts : Array Token) (i : Nat) :=
  ts[i]!.text != "static" || !(["for","expand","if","let"].contains (Frame.FamilyDirective.operation ts i) || Frame.Logical.Static.alternative ts i)

private theorem ordinary_iff : ordinary ts i ↔ ¬At ts i := by
  by_cases key : ts[i]!.text = "static" <;>
    simp [ordinary,Frame.Logical.Static.alternative,At,key,and_assoc,-Bool.not_and]

theorem finish (stop : ts.size ≤ i+1) :
    walk pending codes path ts i levels acc = .ok (acc.push ts.back!) := by
  rw [walk,Vive.Surface.Frame.Logical.Static.walkWith.eq_1,if_pos stop]
  rfl

private theorem resume_end (pending codes path ts i levels acc) :
    let rest := if i+1 ≥ ts.size then none else some (pending,ts)
    rest.elim (.ok (acc.push ts.back!)) (fun next => Frame.Logical.Static.walkWith next.1 codes path next.2 i levels acc) =
      Frame.Logical.Static.walkWith pending codes path ts i levels acc := by
  by_cases done : ts.size ≤ i+1
  · simp only [done,↓reduceIte,Option.elim]
    exact (finish done).symm
  · simp [done]

private theorem unpack (codes path ts i levels acc) :
    walk pending codes path ts i levels acc =
      if ts.size ≤ i+1 then .ok (acc.push ts.back!)
      else (do
        issuedNames pending codes path ts i (rowEnd ts i)
        if ordinary ts i then (do
          let row ← rowTokens pending i (removed ts i levels) codes path (copiedRow ts i levels)
          walk pending codes path ts (rowEnd ts i) (scope i levels) (acc ++ row))
        else (do
          let (kind,first) ← read codes path ts i
          let body ← area codes path ts i first
          resume pending codes path ts i levels acc first body kind)) := by
  unfold walk
  rw [Vive.Surface.Frame.Logical.Static.walkWith.eq_1]
  simp (config := {zeta := false}) only [Frame.RowBinding.foldM,one_row]
  simp only [resume_end]
  rfl

theorem plain (live : i+1 < ts.size) (no : ¬At ts i) :
    walk pending codes path ts i levels acc = (do
      issuedNames pending codes path ts i (rowEnd ts i)
      let row ← rowTokens pending i (removed ts i levels) codes path (copiedRow ts i levels)
      walk pending codes path ts (rowEnd ts i) (scope i levels) (acc ++ row)) := by
  rw [unpack,if_neg (Nat.not_le.mpr live),if_pos (ordinary_iff.mpr no)]

theorem command (live : i+1 < ts.size) (at_ : At ts i) :
    walk pending codes path ts i levels acc = (do
      issuedNames pending codes path ts i (rowEnd ts i)
      let (kind,first) ← read codes path ts i
      let body ← area codes path ts i first
      resume pending codes path ts i levels acc first body kind) := by
  have cmd : ¬ordinary ts i := fun yes => ordinary_iff.mp yes at_
  rw [unpack,if_neg (Nat.not_le.mpr live),if_neg cmd]

theorem perform (live : i+1 < ts.size) (at_ : At ts i) :
    walk pending codes path ts i levels acc = .ok out ↔
      ∃ kind first body, Selected codes path ts i kind first body ∧
        issuedNames pending codes path ts i (rowEnd ts i) = .ok () ∧ resume pending codes path ts i levels acc first body kind = .ok out := by
  rw [command live at_,bind_result]
  constructor
  · rintro ⟨_,names,start⟩
    obtain ⟨⟨kind,first⟩,head,tail⟩ := (bind_result _ _).mp start
    obtain ⟨body,area,more⟩ := (bind_result _ _).mp tail
    exact ⟨_,_,_,⟨live,at_,header_iff.mp head,area_iff.mp area⟩,names,more⟩
  · rintro ⟨kind,first,body,s,names,more⟩
    refine ⟨(),names,(bind_result _ _).mpr ?_⟩
    exact ⟨(kind,first),header_iff.mpr s.header,(bind_result _ _).mpr ⟨body,area_iff.mpr s.interval,more⟩⟩

theorem Selected.resume (h : Selected codes path ts i kind first body)
    (names : issuedNames pending codes path ts i (rowEnd ts i) = .ok ())
    (start : resume pending codes path ts i levels acc first body kind = .ok out) :
    walk pending codes path ts i levels acc = .ok out :=
  (perform h.live h.directive).mpr ⟨kind,first,body,h,names,start⟩

end ViveProofs.Parser.Layout.Static
