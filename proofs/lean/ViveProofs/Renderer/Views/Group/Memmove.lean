-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Relocate
import ViveProofs.Renderer.Views.Relocate.WholeReplay
import ViveProofs.Renderer.Views.Relocate.WholeExpr
import ViveProofs.Renderer.Views.Relocate.WholeLink

/-! Select the physical fallback on unsafe overlap or a short
    range. On the other edge, the preloaded sample and the entire
    moved range agree with the projected label cycle. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Program (advance ordinary openMove resolve)
open Renderer.Copying.Allocations (Mirror)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)
variable (site : f.proc.code[pc]? = some (.step (.cmp .eq (.reg i) z) y n)) (ok : FullCopy f plan i)
include typed cur site ok

private theorem movingCursors :
    ∃ j, Relocate.Inputs ok.route j cs ∧ (j.direct → ∃ base, Relocate.Covered j.view base m.regions) := by
  obtain ⟨j,hold,back⟩ := suppliedCursors typed cur site ok.toRelocation
  exact ⟨j,hold,fun take => back (Relocate.steady.mp take).2.2 (Relocate.steady.mp take).2.1⟩

theorem memmoveLinked (initial : Mirror bases m.regions flat) :
    ∃ j, plan.project.capture f.worker.vars cs = some j ∧ C.Views.test (C.Views.lookup f.worker.vars cs) plan.guard_ = some j.direct ∧
      (j.direct → ∃ o b, j.view.load? m.regions j.last = some b ∧ o.last = some b ∧ j.snapshot m.regions j.laps.toNat = some o ∧
        Mirror bases o.heap ((Relocate.arguments j bases j.laps.toNat).region.whole.snapshot flat)) := by
  obtain ⟨j,held,ready⟩ := movingCursors typed cur site ok
  refine ⟨j,held.capture,Relocate.Direct.conditionValue held,?_⟩
  intro take
  obtain ⟨_,back⟩ := ready take
  obtain ⟨out,snapshot,observes⟩ := Relocate.memmove take back initial
  obtain ⟨b,prior,last⟩ := Relocate.lastSample take ((Relocate.frozen take (Nat.le_refl _)).symm.trans snapshot)
  exact ⟨out,b,prior,last,snapshot,observes⟩

theorem memmove : ∃ l, (l = plan.project.fallback ∨ l = plan.direct) ∧
    Adjustment (resolve unit.definitions) im.definition.worker.params.length
      (ordinary (resolve unit.definitions) f.worker ⟨l,cs,m.regions⟩ ls)
      (openMove (resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable plan) := by
  obtain ⟨j,held,ready⟩ := movingCursors typed cur site ok
  rw [openMove,Relocate.Direct.conditionValue held]
  cases take : j.direct
  · exact ⟨_,.inr rfl,.standard .same⟩
  obtain ⟨_,back⟩ := ready take
  obtain ⟨target,post,seq⟩ := Relocate.finished (ks:=ls) (find:=resolve unit.definitions) held ok.sample ok.exit take back
  simp only [held.capture,post]
  have shape := ok.route.row .test
  change f.worker.fetch plan.project.fallback = some _ at shape
  have path := seq.rest
  rw [advance,shape] at path
  exact ⟨_,.inl rfl,.fused path⟩
end ViveProofs.Renderer.Views.Group
