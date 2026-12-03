-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Counted.Machine

/-! First instruction at a scoped dispatch. Both ordinary and
    counted copies start with the incoming operand values. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Program (advance ordinary inside)
variable {get : C.Views.Program.Resolver} {w : C.Views.Worker}

theorem selectBranch (typed : Core.Typing.WellTyped p root notes) (controls : Typed.Dispatch p root notes)
    (act : Typed.Active p root notes policy q start pc s) (site : q.code[pc]? = some ins)
    (st : Storage w.vars.length m s cs) (fetch : w.fetch loc = some b) (h : Choice w ins b t) :
    ∃ l, (l = t.yes ∨ l = t.no) ∧ CountedLoop.Follows
      (ordinary get w ⟨l,cs,m.regions⟩ ls) (advance get w ⟨loc,cs,m.regions⟩ ls) := by
  cases h with
  | gate ready =>
    obtain ⟨l,pick,taken⟩ := chooses typed controls act site st ready
    refine ⟨l,taken,?_⟩
    simp only [advance,fetch,pick]
    exact .same
  | loop shape =>
    obtain ⟨_,raw,_⟩ := activeStep (m:=m) (op:=.cmp _ _ _) rfl typed controls act site
    obtain ⟨_,a,rest⟩ := Result.bind_ok raw
    obtain ⟨_,b,_⟩ := Result.bind_ok rest
    rcases CountedLoop.opening (heap:=m.regions) shape (st.word a) (st.word b) with skip | ⟨c,run_,track⟩
    · refine ⟨_,.inr rfl,?_⟩
      simp only [advance,fetch,skip]
      exact .same
    · refine ⟨_,.inl rfl,?_⟩
      simp only [advance,fetch,run_]
      have physical := CountedLoop.interior (get:=get) (ks:=ls) track
      rw [track.ordinary] at physical
      exact physical

end ViveProofs.Renderer.Views.Group
