-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Local
import Vive.Compiler.Optimization.Intervals.History

/-! Validate a comparison in the original worker against a single
    target jump. The shape certifies both source reads, and the
    interval solution decides the branch. -/
namespace Vive.Compiler.Optimization.Intervals
open Core Reference FrameOccupancy.Composition Visibility

abbrev Fits (m : Hidden) (positions : Positions) (facts : Point) (cmp : Cmp) (x y : Arg) (yes no dst : Nat) :=
  m.covered (positions dst) ∧ WordOperand facts.shape.get x ∧ WordOperand facts.shape.get y ∧
    (choose facts.intervals.get cmp x y).map (fun ok => if ok then yes else no) = some dst

theorem folded (f : Fits m positions facts c x y yes no dst) :
    Local m positions facts (.step (.cmp c x y) yes no) (.jump dst) := by
  obtain ⟨keep,l,r,target⟩ := f
  obtain ⟨b,h,edge⟩ := Option.map_eq_some.mp target
  refine ⟨rfl,rfl,fun seen agree => ?_⟩
  obtain ⟨_,slots⟩ := seen.typed
  obtain ⟨u,first⟩ := slots.word l
  obtain ⟨v,second⟩ := slots.word r
  have decision := seen.intervals.choose h first second
  change (if b then yes else no) = dst at edge
  simp only [perform,runOp,first,second,pure,Except.pure,bind,Except.bind,decision,edge,Except.map]
  exact .done (agree.widen keep)

def check (m : Hidden) (positions : Positions) (facts : Point) (c : Cmp) (x y : Arg) (yes no dst : Nat) :
    Option (PLift (Local m positions facts (.step (.cmp c x y) yes no) (.jump dst))) :=
  if ok : Fits m positions facts c x y yes no dst then some ⟨folded ok⟩ else none

end Vive.Compiler.Optimization.Intervals
