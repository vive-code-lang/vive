-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Available
import ViveProofs.Renderer.Views.Scan.Opening

/-! Recover the input views at a private comparison site. The
    suspended return route covers precisely the parameter prefix. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions}
variable {cfg : Fields p root} {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}

private theorem receiving (frames : Stack im notes policy scope m f start ks ls) (nested : f.proc.decl.name ≠ root) :
    Scan.Returning f.worker.params.length ls := by
  cases frames with
  | root form =>
    have found : p.procs.find? (·.decl.name == root) = some im.proc := by simpa using im.found
    have same : im.proc.decl.name = root := by simpa using List.find?_some found
    exact (nested (by rw [form.proc]; exact same)).elim
  | push b site fetch before opened older form =>
    refine ⟨_,_,rfl,?_⟩
    change b.routes.length ≤ f.worker.params.length
    rw [form.params,←size b,b.binds.1]
    exact Nat.le_refl _

theorem scan (cur : Current im notes policy scope m f start pc s cs loc) (stack : Stack im notes policy scope m f start ks ls)
    (ok : ScanCheck f root t i j) (lo : readArg s (.reg i) = .ok x) (hi : readArg s (.reg j) = .ok y) :
    ∃ l, (l = t.choices.yes ∨ l = t.choices.no) ∧ CountedLoop.Follows (C.Views.Program.ordinary resolve f.worker ⟨l,cs,m.regions⟩ ls)
      (C.Views.Program.openScan resolve f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable t) := by
  obtain ⟨_,a,l,ra,_⟩ := viewRetained cur ok.left
  obtain ⟨_,b,r,rb,_⟩ := viewRetained cur ok.right
  have links := ok.checked.shape.vars
  have ka := Option.some.inj (l.symm.trans links.2.2.2.1)
  have kb := Option.some.inj (r.symm.trans links.2.2.2.2.1)
  rw [ka] at ra
  rw [kb] at rb
  apply Scan.selected ok.checked (idx:=x) (limit:=y) _ _ ra rb cur.storage.size (receiving stack ok.called)
  · rw [ok.start]; exact cur.storage.wideWord (ok.start ▸ links.1) lo
  · rw [ok.stop]; exact cur.storage.wideWord (ok.stop ▸ links.2.2.2.2.2.2) hi

end ViveProofs.Renderer.Views.Group
