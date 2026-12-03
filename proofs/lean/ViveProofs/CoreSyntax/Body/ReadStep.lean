-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Progress

/-! Body directives and byte-layout operand expansion preserve the
    label read from the author's original line. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend.Body

theorem layout_command (read : ByteFields.resolveLine layouts select line = .ok revised) :
    revised.words.head? = line.words.head? := by
  unfold ByteFields.resolveLine at read
  simp only [pure_bind] at read
  split at read
  · rename_i first rest words
    split at read
    · split at read
      · obtain ⟨_,_,read⟩ := Result.bind_ok read
        split at read <;> cases read
        · rw [words]; rfl
        · rfl
      · cases read; rfl
    · obtain ⟨_,_,read⟩ := Result.bind_ok read
      split at read <;> cases read
      · rw [words]; rfl
      · rfl
  · cases read; rfl

private theorem sameLabel {a b : List String} (head : a.head? = b.head?) :
    (Vive.Source.statement a).1 = (Vive.Source.statement b).1 := by
  cases a <;> cases b <;> simp_all [Vive.Source.statement]
  split <;> rfl

theorem layout_label (read : ByteFields.resolveLine layouts select line = .ok revised) :
    writtenLabel revised = writtenLabel line :=
  sameLabel (layout_command read)

private theorem Progress.from_locals (h : Progress {p with locals := xs} seen label q next) :
    Progress p seen label q next := by
  refine ⟨h.valid,h.index,Expansion.trans ?_ h.emitted⟩
  cases label <;> exact .straight rfl List.prefix_rfl rfl

private theorem declare_same (read : declare resolve r loc words = .ok next) :
    next.proc = r.proc ∧ next.sourceLabels = r.sourceLabels := by
  unfold declare at read
  obtain ⟨_,_,read⟩ := Result.bind_ok read
  obtain ⟨⟨_,_⟩,_,read⟩ := Result.bind_ok read
  cases read
  exact ⟨rfl,rfl⟩

private theorem stripLocation (h : problemAt loc x = .ok value) : x = .ok value := by
  cases x <;> simp_all [problemAt,Except.mapError]

theorem step_progress (read : step resolve records fields r line = .ok next) :
    Progress r.proc r.sourceLabels (writtenLabel line) next.proc next.sourceLabels := by
  unfold step at read
  simp only [pure_bind,bind_pure] at read
  split at read
  case' isTrue =>
    split at read
    case h_1 words src =>
      obtain ⟨p,labels⟩ := declare_same read
      rw [p, labels, writtenLabel, src, statement_plain (w := "locals") (by decide)]
      exact .unmarked (.refl _)
    apply Progress.from_locals (xs := r.locals.toList)
  all_goals
    obtain ⟨⟨proc,labels⟩,append,final⟩ := Result.bind_ok read
    cases final
    have append_ := stripLocation append
    split at append_
    · exact appendLine_progress append_
    · obtain ⟨_,expanded,read⟩ := Result.bind_ok append_
      rw [← layout_label expanded]
      exact appendLine_progress read

end ViveProofs.CoreSyntax.Body
