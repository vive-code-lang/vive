-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Progress
import ViveProofs.CoreSyntax.Call.Mode

/-! Body directives and byte-layout operand expansion preserve the
    label read from the author's original line. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend.Body

private theorem no_fault (h : ByteFields.operands? layouts recv "fault" args = .ok (some [])) : False := by
  unfold ByteFields.operands? at h
  dsimp only at h
  split at h
  · rename_i yes
    simp [yes,pure,Except.pure] at h
    obtain ⟨rs,ok,last⟩ := Result.bind_ok h
    cases last
    cases args with
    | nil => cases yes
    | cons =>
      have no := Call.not_direct "fault" (by decide) (by decide)
      simp only [ByteFields.extentArgs,if_neg no,pure_bind] at ok
      rw [List.mapM_cons] at ok
      obtain ⟨_,_,ok⟩ := Result.bind_ok ok
      obtain ⟨_,_,ok⟩ := Result.bind_ok ok
      cases ok
  · rename_i no
    simp [no,pure,Except.pure] at h
    cases h

private theorem no_literal (h : ByteFields.operands? layouts recv word args = .ok (some ys)) : word::ys ≠ ["fault"] := by
  rintro eq
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  exact no_fault h

theorem layout_info (read : ByteFields.resolveLine layouts select line = .ok revised) :
    revised.words.head? = line.words.head? ∧ Stamp (command line) (command revised) := by
  unfold ByteFields.resolveLine at read
  split at read
  · rename_i c eq
    obtain ⟨args,_,read⟩ := Result.bind_ok read
    cases read
    refine ⟨?_,.generated rfl ?_⟩
    · simp only [Line.words,eq,Vive.Source.Instruction.words,Vive.Source.SuppliedCall.words]
      cases c.label <;> rfl
    · simp [command,Line.words,Vive.Source.Instruction.words,Call.Supplied.statement,Call.Supplied.body]
  unfold ByteFields.resolveText at read
  simp only [pure_bind] at read
  split at read
  · rename_i first rest words
    split at read
    · rename_i label
      split at read
      · obtain ⟨res,rule,read⟩ := Result.bind_ok read
        cases res with
        | none => cases read; exact ⟨rfl,.same _⟩
        | some body =>
          cases read
          refine ⟨by rw [words]; rfl,.generated rfl ?_⟩
          change (Vive.Source.statement (first :: _ :: body)).2 ≠ ["fault"]
          rw [Vive.Source.statement,if_pos label]
          exact no_literal rule
      · cases read; exact ⟨rfl,.same _⟩
    · rename_i plain
      obtain ⟨res,rule,read⟩ := Result.bind_ok read
      cases res with
      | none => cases read; exact ⟨rfl,.same _⟩
      | some body =>
        cases read
        refine ⟨by rw [words]; rfl,.generated rfl ?_⟩
        change (Vive.Source.statement (first :: body)).2 ≠ ["fault"]
        rw [Vive.Source.statement,if_neg plain]
        exact no_literal rule
  · cases read; exact ⟨rfl,.same _⟩

theorem layout_command (read : ByteFields.resolveLine layouts select line = .ok revised) :
    revised.words.head? = line.words.head? := (layout_info read).1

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

private theorem from_locals (ln : Line) (p : Proc) (h : Progress {p with locals := xs} seen label q next ∧
    Writes ln p.body q.body) : Progress p seen label q next ∧ Writes ln p.body q.body :=
  ⟨h.1.from_locals,h.2⟩

theorem step_emits (read : step resolve records fields r line = .ok next) :
    Progress r.proc r.sourceLabels (writtenLabel line) next.proc next.sourceLabels ∧
      Writes (command line) r.proc.body next.proc.body := by
  unfold step at read
  simp only [pure_bind,bind_pure] at read
  split at read
  case' isTrue =>
    split at read
    case h_1 words src =>
      obtain ⟨p,labels⟩ := declare_same read
      rw [p, labels, writtenLabel, src, statement_plain (w := "locals") (by decide)]
      exact ⟨.unmarked (.refl _),.nil _⟩
    apply from_locals (xs := r.locals.toList)
  all_goals
    obtain ⟨⟨proc,labels⟩,append,final⟩ := Result.bind_ok read
    cases final
    have append_ := stripLocation append
    split at append_
    · exact appendLine_emits append_
    · obtain ⟨_,expanded,read⟩ := Result.bind_ok append_
      rw [← layout_label expanded]
      obtain ⟨labels,sites⟩ := appendLine_emits read
      exact ⟨labels,sites.source (layout_info expanded).2⟩

theorem step_progress (read : step resolve records fields r line = .ok next) :
    Progress r.proc r.sourceLabels (writtenLabel line) next.proc next.sourceLabels := (step_emits read).1

end ViveProofs.CoreSyntax.Body
