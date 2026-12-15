-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Transition
import ViveProofs.Renderer.Views.Numeric.Operands
import ViveProofs.Renderer.Views.Numeric.Action
import ViveProofs.Renderer.Views.Numeric.Dispatch
import ViveProofs.Renderer.Floating.Platform

/-!
At a numerical label, the stored IEEE bits and selected continuation agree with the reference machine. Pending loans, caller frames and every byte in the heap survive the step.
-/

namespace ViveProofs.Renderer.Views.Group

open Vive Core Reference Native ViewC.Group
open Interleaving (Addresses Confined)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions}
  {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}

theorem numerical (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) (site : f.proc.code[pc]? = some (.step (.scalar d op) y n))
    (fetch : f.worker.fetch loc = some b) (spec : ViewC.Numeric.site f.worker loc d op y n) :
    Ordinary cur stack edits := by
  obtain ⟨eff,raw,act⟩ := activeStep (m:=m) (op:=.scalar d op) rfl typed (dispatch im typed) cur.typed site
  unfold ViewC.Numeric.site ViewC.Numeric.form? at spec
  rw [fetch] at spec
  simp only [Option.some_bind] at spec
  cases parsed : C.Views.Numeric.form b with
  | none => simp [parsed] at spec
  | some form =>
    rw [parsed] at spec
    obtain ⟨match_,yes,no⟩ := spec
    have pos := match_.2.2.1
    have edge := Numeric.edges parsed
    have path : StagedPath p policy f.proc start (if eff.ok then y else n) eff.slots := .op cur.history site raw
    have gates {label : String} (mem : label ∈ b.targets) := carryExtent cur.gates fetch mem (by rw [Numeric.offered parsed]; rfl)
    have simple : Renderer.Views.Ordinal.regular b := by cases b <;> first | rfl | cases parsed
    have action := Numeric.execute Renderer.Floating.reference_contract cur.storage match_ raw
    cases action with
    | refuse check run =>
      have next : Current im notes policy scope m f start n s c (ViewC.Numeric.refusal form) :=
        ⟨cur.member, gates (edge.2 check), cur.received, no check, act, path,
          Loans.stay fetch (edge.2 check) cur.pins, cur.normalized, cur.storage, cur.permits,cur.ordinals.more cur.live fetch (edge.2 check) simple (fun _ _ => rfl) (.op site raw),
          Numeric.record cur.memos f.motion.accepted fetch parsed run (edge.2 check) (Motion.stay _ _ _)⟩
      refine ⟨_,Library.advance_step site raw,?_⟩
      rw [Numeric.dispatch parsed fetch run]
      exact .next next stack edits
    | @assign v word enc put run =>
      let out := c.set! d (some (.word word))
      have pinned : Loans.Pinned f.worker form.next out :=
        Loans.update fetch edge.1 cur.pins (Numeric.touched parsed pos) (by simp)
      have next : Current im notes policy scope m f start y (s.set! d (some v)) out form.next :=
        ⟨cur.member,gates edge.1,cur.received,yes,act,path,pinned,C.Views.Normalized.put cur.normalized put,
          cur.storage.updated (number_bound pos) enc,fun r i h => cur.permits r i ((Effects.assign (m:=m) d word).permits r i h),cur.ordinals.more cur.live fetch edge.1 simple (fun _ => Renderer.Views.Iteration.Keeps.write (number_bound pos)) (.op site raw),
          Numeric.record cur.memos f.motion.accepted fetch parsed run edge.1 (Motion.changed (Numeric.touched parsed pos))⟩
      refine ⟨_,Library.advance_step site raw,?_⟩
      rw [Numeric.dispatch parsed fetch run]
      exact .next next stack edits

end ViveProofs.Renderer.Views.Group
