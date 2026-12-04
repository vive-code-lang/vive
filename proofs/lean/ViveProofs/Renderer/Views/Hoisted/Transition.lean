-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Hoisted.Evaluation
import ViveProofs.Renderer.Views.Group.Primitive

/-! For a true flag the reached index is covered by a checked
    span. For a false flag the original C bounds test runs.
    Both realize the reference transfer with its exact memory. -/
namespace ViveProofs.Renderer.Views.Hoisted
open Vive Core Reference Native ViewC.Group Native.ViewC.Hoisted Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)
variable {raw b : C.Views.Block} {plan : AccessPlan p root f.proc}

include cur in
theorem selected {r : Region f.proc f.worker} (covers_ : covers r loc pc op slot) :
    ∃ v, Stored f.worker.vars cs slot v ∧ ((!v) = false → Positioned s op) := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem] at covers_
  obtain ⟨⟨⟨eq,member⟩,bound⟩,region⟩ := covers_
  obtain ⟨v,val,on⟩ := cur.ordinals.flags r member cur.live bound
  refine ⟨v,eq ▸ val,?_⟩
  intro ok i idx width view offset addr seen read
  obtain ⟨entry,lap,x,y,k,size,opened,path⟩ := on (by simpa using ok)
  simp only [addr,Option.any_some] at region
  obtain ⟨_,_,_,_,fits⟩ := Ordinal.visited r.audit opened size path region read
  simpa [(byteStorage seen).extent] using fits

include cur in
theorem follows (rule : Form f plan pc loc op y n b) (ran : runOp policy s m op = .ok effect) :
    Follows b f.worker.vars m cs y n effect (some ⟨f.worker.params.length,f.worker.vars⟩) := by
  cases rule with
  | octet hit spec small =>
    obtain ⟨v,val,on⟩ := selected cur hit
    obtain ⟨out,run_,st,change_⟩ := testedByte cur.storage (spec.2.2 v) spec.1 (fun _ => spec.2.1) on (fun no => narrow cur plan (small no)) ran
    exact ⟨out,(octet val).trans run_,st,change_⟩
  | field hit spec small =>
    obtain ⟨v,val,on⟩ := selected cur hit
    obtain ⟨out,run_,st,change_⟩ := (Packed.transfer cur.storage (spec.2 v) on (fun no => narrow cur plan (small no)) ran).follows
    exact ⟨out,(field val spec.1).trans run_,st,change_⟩

variable (stack : Stack im notes policy scope m f start ks ls) (edits : Interleaving.Confined scope before m)

include typed cur stack edits in
theorem advance (site : f.proc.code[pc]? = some (.step op y n)) (fetch : f.worker.fetch loc = some raw)
    (same : C.Views.Control.target raw = b) (rule : Form f plan pc loc op y n b) : Ordinary cur stack edits :=
  transfer typed cur stack edits site fetch same (flaggedAtom rule) (fun _ ran => follows cur rule ran)

end ViveProofs.Renderer.Views.Hoisted
