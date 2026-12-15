-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Available
import ViveProofs.Renderer.Views.Group.Occupancy
import ViveProofs.Renderer.Views.Scan.Opening

/-! Recover the input views at a comparison site. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions}
variable {cfg : Fields p root} {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}

theorem scan (cur : Current im notes policy scope m f start pc s cs loc mode)
    (ok : ScanCheck f t i j) (lo : readArg s (.reg i) = .ok x) (hi : readArg s (.reg j) = .ok y) :
    ∃ l, (l = t.choices.yes ∨ l = t.choices.no) ∧ CountedLoop.Follows (C.Views.Program.ordinary resolve f.worker ⟨l,cs,m.regions⟩ ls)
      (C.Views.Program.openScan resolve f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable t) := by
  obtain ⟨_,a,l,ra,_⟩ := viewRetained cur ok.left
  obtain ⟨_,b,r,rb,_⟩ := viewRetained cur ok.right
  have links := ok.checked.shape.vars
  have ka := Option.some.inj (l.symm.trans links.2.2.2.1)
  have kb := Option.some.inj (r.symm.trans links.2.2.2.2.1)
  rw [ka] at ra
  rw [kb] at rb
  apply Scan.selected ok.checked (idx:=x) (limit:=y) _ _ ra rb cur.storage.size
  · rw [ok.start]; exact cur.wideWord (ok.start ▸ links.1) lo
  · rw [ok.stop]; exact cur.wideWord (ok.stop ▸ links.2.2.2.2.2.2) hi

theorem Related.scanned {initial : Memory} {get : C.Views.Program.Resolver}
    (h : Related im notes policy scope initial src (C.Views.Program.advance get f.worker state ls))
    (stack : Stack im notes policy scope m f start ks ls) (track : Scan.Tracked f.worker current physical state) :
    Related im notes policy scope initial src (C.Views.Program.scan f.worker physical current ls) := by
  cases track with
  | active step => exact h.follow (Scan.interior step)
  | done tail same =>
    rcases Scan.closure (get:=get) tail same (fun ok => stack.delivers (ok:=ok) same) with run | done
    · exact h.follow run
    · exact h.deliver done

end ViveProofs.Renderer.Views.Group
