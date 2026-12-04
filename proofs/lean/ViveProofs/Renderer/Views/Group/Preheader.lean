-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Preheader.Count
import ViveProofs.Renderer.Views.Preheader.Helpers

/-! Every prefix of a parsed preheader has a defined result on
    the reached C frame. Both edges can be validated against the
    same source PC, with injected assumptions where required. -/
namespace ViveProofs.Renderer.Views.Preheader
open Vive C.Views.Preheader
open Vive.Core Reference Native ViewC.Group Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
open ViewC.Group.Preheader (Ready prepared)

private theorem all {check : α → Option Bool} {xs : List α}
    (total : ∀ x ∈ xs, ∃ b, check x = some b) : ∃ b, every check xs = some b := by
  induction xs with
  | nil => exact ⟨true,rfl⟩
  | cons h t ih =>
    obtain ⟨b,v⟩ := total h (by simp)
    obtain ⟨c,tail⟩ := ih (List.forall_mem_cons.mp total).2
    cases b <;> simp [every,v,tail]

include typed cur in
theorem after (k : UInt64) (ok : prepared f pc t) :
    ∃ b, clause standard (context f cs (some k)) k t = some b := by
  cases t
  · obtain ⟨b,read⟩ := pred (counts:=some k) typed cur ok
    exact ⟨b,condition read⟩
  · obtain ⟨size,hi⟩ := valueOf (counts:=some k) typed cur ok.1
    obtain ⟨base,lo⟩ := valueOf (counts:=some k) typed cur ok.2
    simp [clause,C.Views.Preheader.Span.args,integer hi,integer lo,standard]

include typed cur in
theorem computed (ok : Ready f pc g) : ∃ count, g.eval standard (C.Views.lookup f.worker.vars cs) = some count := by
  have early : ∀ x ∈ g.before, ∃ b, C.Views.test (context f cs none) x = some b := by
    intro x h
    obtain ⟨b,read⟩ := pred (counts:=none) typed cur (ok.before x h)
    exact ⟨b,condition read⟩
  obtain ⟨b,prefix_⟩ := all early
  obtain ⟨k,count⟩ := measured typed cur ok.count
  unfold context at prefix_ count
  simp only [Guard.eval,prefix_,count,bind,Option.bind]
  cases b
  · exact ⟨none,rfl⟩
  cases k
  · exact ⟨none,rfl⟩
  · rename_i k
    obtain ⟨b,rest⟩ := all (fun e h => after typed cur k (ok.after e h))
    unfold context at rest
    cases b <;> simp [rest]

end ViveProofs.Renderer.Views.Preheader

namespace ViveProofs.Renderer.Views.Group
open Vive Core Reference Native ViewC.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}

theorem preheader (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
    {d : C.Views.Preheader.Dispatch} (ok : ViewC.Group.Preheader.Ready f pc d.toGuard) :
    ∃ l, d.choose (C.Views.lookup f.worker.vars cs) = some l ∧ (l = d.yes ∨ l = d.no) := by
  obtain ⟨n,h⟩ := Renderer.Views.Preheader.computed typed cur ok
  rw [C.Views.Preheader.Dispatch.choose,h]
  cases n
  · exact ⟨_,rfl,.inr rfl⟩
  · exact ⟨_,rfl,.inl rfl⟩

end ViveProofs.Renderer.Views.Group
