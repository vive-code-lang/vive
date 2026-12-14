-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Iteration.Clock
import ViveProofs.Renderer.Views.Group.Primitive

/-! A counted-lap edge realizes the selected source comparison
    or the jump to the next iteration. Updating private words
    keeps the shared heap and caller frame at this exact step. -/
namespace ViveProofs.Renderer.Views.Iteration
open Vive Core Reference Native ViewC.Group Native.ViewC.Ordinal Native.ViewC.Iteration Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)
open C.Views.Control (target)
open C.Views.Iteration (Increment)
variable {raw block : C.Views.Block} {plan : AccessPlan p root f.proc}
variable (stack : Stack im notes policy scope m f start ks ls) (edits : Interleaving.Confined scope before m)

include typed cur stack edits in
theorem advance (site : f.proc.code[pc]? = some ins) (fetch : f.worker.fetch loc = some raw) (same : target raw = block)
    (valid : ViewC.Iteration.Step f pc loc ins block) : Ordinary cur stack edits := by
  cases valid with
  | clock sel eq =>
    exact transfer typed cur stack edits site fetch same rfl (fun _ ran => goes cur sel eq ran)
  | @increment r k d sel spec attached within =>
    have b : raw = .increment d := by cases raw <;> first | contradiction | exact same
    subst raw
    obtain ⟨entry,i,x,y,count,h⟩ := cur.ordinals.counted r sel.1 cur.live sel.2.1
    obtain ⟨out,run_,retained,_⟩ := tick r.declared spec (h.cells sel.2.2.1) cur.storage.physical
    have live := repeat_ cur.ordinals.counted cur.live fetch (.jump site) cur.storage.physical run_
    have state := updated cur sel.2.2.2 retained attached within (cur.retain fetch (.head _) rfl)
      (cur.typed.jump typed (Renderer.Views.Group.dispatch im) site)
      (.jump cur.history site) (carryExtent cur.gates fetch (.head _) rfl) (Loans.stay fetch (.head _) cur.pins) ⟨live,Hoisted.Running.absent fetch (.head _) rfl⟩
    refine ⟨.next ⟨f.proc,k,s⟩ ks m,by simp [Machine.advance,site,pure,Except.pure],?_⟩
    simp only [C.Views.Program.ordinary,fetch,C.Views.Program.increment,run_]
    exact .next state stack edits

include typed cur stack edits in
theorem replaced (site : f.proc.code[pc]? = some (.step op y n)) (fetch : f.worker.fetch loc = some raw)
    (same : target raw = b) (rule : Alias f pc loc b original) (ok : Primitive false f plan pc loc (.step op y n) original) :
    Ordinary cur stack edits :=
  transfer typed cur stack edits site fetch same (primitiveAtom ok) fun e ran => by
    obtain ⟨out,step_,st,change_⟩ := followPrimitive typed cur stack site ok ran
    exact ⟨out,(alias typed cur rule).trans step_,st,change_⟩

end ViveProofs.Renderer.Views.Iteration
