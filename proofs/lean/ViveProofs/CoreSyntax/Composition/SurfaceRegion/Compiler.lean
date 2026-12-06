-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.SurfaceRegion.Region

/-! Drive the production body reader at the located opener. Its
    payload is the captured code and its next row follows the
    same closing marker. -/
namespace ViveProofs.CoreSyntax.Composition.SurfaceRegion
open Embedded (ending_at_iff Payload)
open Vive.Source.Bodies (Context State)

theorem Located.step_iff (r : Located text x) (ctx : Context) (s : State)
    (cur : s.blocks.current = some d) (proc : d.procedure.isSome) (empty : d.body.isEmpty) (physical : ¬d.isTypedAssembly) :
    ctx.step x.first s = .ok (next,skip) ↔
      Payload ctx x.first x.last s d x.mixed x.dest x.code next ∧ x.first.after.advance skip = x.last.after := by
  have written := r.first.authored
  have opening := (written.words _).mp rfl
  rw [Embedded.body_iff written ctx s cur proc empty physical opening r.opening]
  constructor
  · rintro ⟨src,last,body,start,area,rest⟩
    have origin := (ending_at_iff (path := ctx.path) written).mpr r.capture
    have result := (ending_at_iff (path := ctx.path) written).mpr ⟨src,start,area⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj (result.symm.trans origin)))
    exact rest
  · intro ok
    obtain ⟨src,from_,area⟩ := r.capture
    exact ⟨src,_,_,from_,area,ok⟩

end ViveProofs.CoreSyntax.Composition.SurfaceRegion
