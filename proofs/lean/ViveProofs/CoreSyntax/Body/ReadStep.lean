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
      have storage : Vive.Source.Targets.storageHandler "fault" = false := by decide
      simp only [ByteFields.extentArgs,storage,Bool.or_false,if_neg no,pure_bind] at ok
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

def atLine (r : Reader) :=
  if r.sourceLabels.isEmpty && r.proc.body.isEmpty then {r.proc with locals := r.locals.toList} else r.proc

theorem atLine_body (r : Reader) : (atLine r).body = r.proc.body := by
  unfold atLine
  split <;> rfl

inductive StepView (resolve : Vive.Frontend.Header.Resolve) (records : List Record) (fields : List ByteFields)
    (r : Reader) (ln : Line) (p : Proc) (t : Reader) : Prop where
  | declaration (words) (src : ln.words = "locals" :: words)
      (ok : declare resolve r ln.location words = .ok t)
  | unwind (words) (src : ln.words = "unwind" :: words)
      (proc : t.proc = {p with priorityFields? := t.proc.priorityFields?})
      (labels : t.sourceLabels = r.sourceLabels) (locals : t.locals = r.locals)
  | command (priorities) (site : priorities = ln.priorities ∨ Vive.Source.Targets.unwindSite ln.content)
      (locals : t.locals = r.locals) (ok : (do
        let row := {ln with priorities}
        let line ← if fields.isEmpty then pure row else
          ByteFields.resolveLine fields (FieldProjection.extentReceiver records p) row
        appendLine resolve records p r.sourceLabels line) = .ok (t.proc,t.sourceLabels))

theorem step_view (read : step resolve records fields r ln = .ok next) :
    StepView resolve records fields r ln (atLine r) next := by
  unfold step at read
  simp only [pure_bind,bind_pure] at read
  split at read
  case' isTrue yes =>
    simp only [atLine,yes,if_true]
    split at read
    case' h_1 words src =>
      split at read
      case isTrue => exact .declaration words src read
  case' isFalse no => simp only [atLine,no,Bool.false_eq_true,if_false]
  all_goals
    split at read
    case h_1 words src =>
      split at read
      · cases read
      · obtain ⟨⟨_,_⟩,_,e⟩ := Result.bind_ok read
        cases e
        exact .unwind words (by simp [Line.words,src,Vive.Source.Instruction.words]) rfl rfl rfl
    obtain ⟨⟨proc,labels⟩,ok,e⟩ := Result.bind_ok read
    cases e
    have raw := Result.of_mapError ok
    have same (i : FieldProjection.ExtentIndex) : i.val = FieldProjection.extentReceiver := i.property
    simp only [same] at raw
    split at raw
    · first
      | exact .command ln.priorities (.inl rfl) rfl raw
      | exact .command r.priorities (.inr (by assumption)) rfl raw
    · first
      | cases raw
      | split at raw
        · exact .command r.priorities (.inr (by assumption)) rfl raw
        · cases raw

private theorem atLine_emits (r : Reader) (h : Progress (atLine r) seen label q next ∧
    Writes ln (atLine r).body q.body) : Progress r.proc seen label q next ∧ Writes ln r.proc.body q.body := by
  unfold atLine at h
  split at h
  · exact ⟨h.1.from_locals,h.2⟩
  · exact h

theorem step_emits (read : step resolve records fields r line = .ok next) :
    Progress r.proc r.sourceLabels (writtenLabel line) next.proc next.sourceLabels ∧
      Writes (command line) r.proc.body next.proc.body := by
  cases step_view read with
  | declaration words src ok =>
    obtain ⟨p,labels⟩ := declare_same ok
    rw [p, labels, writtenLabel, src, statement_plain (w := "locals") (by decide)]
    exact ⟨.unmarked (.refl _),.nil _⟩
  | unwind words src proc labels _ =>
    apply atLine_emits r
    rw [proc,labels,writtenLabel,src,statement_plain (w := "unwind") (by decide)]
    exact ⟨.unmarked (.straight rfl List.prefix_rfl rfl),.nil _⟩
  | command priorities _ _ ok =>
    apply atLine_emits r
    split at ok
    · have result := appendLine_emits ok
      exact result
    · obtain ⟨_,expanded,read⟩ := Result.bind_ok ok
      have same := layout_label expanded
      change writtenLabel _ = writtenLabel line at same
      rw [← same]
      obtain ⟨labels,sites⟩ := appendLine_emits read
      have written := sites.source (layout_info expanded).2
      exact ⟨labels,written⟩

theorem step_progress (read : step resolve records fields r line = .ok next) :
    Progress r.proc r.sourceLabels (writtenLabel line) next.proc next.sourceLabels := (step_emits read).1

end ViveProofs.CoreSyntax.Body
