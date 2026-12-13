-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Staging
import ViveProofs.CoreSyntax.Call.Supplied
import ViveProofs.CoreSyntax.Layouts.Rules.Calls

/-! A restricted statement accepted by the frontend installs
    its exact policy on the call that consumes the corresponding
    physical operands, including after scalar writeback staging. -/
namespace ViveProofs.CoreSyntax.Call.Forwarding
open Vive.Core (Proc Line Result)
open Vive.Core.Syntax (appendCall callLimit)
open Vive.Frontend.Body (resolveCall appendInstruction appendStatement appendLine)
open Permissions (Limits)

theorem instruction (words : (line : Line).words = "call" :: target :: args)
    (raw : ∀ c, line.content ≠ .invoke c)
    (ok : appendInstruction resolve p line = .ok q) :
    Emitted p.body.size line target (line.content.before args) q.body := by
  unfold appendInstruction at ok
  rw [words] at ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨ln,read,ok⟩ := Result.bind_ok ok
  unfold resolveCall at read
  obtain ⟨⟨_,_⟩,_,read⟩ := Result.bind_ok read
  obtain ⟨_,_,read⟩ := Result.bind_ok read
  cases read
  cases content : line.content with
  | supplied c =>
    simp only [content] at ok
    have same := Supplied.callee (c := c) (by simpa [Line.words,content,Vive.Source.Instruction.words] using words)
    rw [←same]
    have h := appendSupplied ok
    exact h
  | invoke c => exact (raw _ content).elim
  | text _ =>
    simp only [content] at ok
    have h := append (p := p) (callee := target) (args := args) (by simpa [Line.words,content,Vive.Source.Instruction.words] using words) ok
    exact h

def Attached (p : Proc) (line : Line) (op target : String) (args : List String) (row : Line) :=
  ∃ gs ps, Groups args gs ∧ Limits ((inputs p gs).map Prod.fst) op ps ∧
    Staged p.body.size {line with effectLimit := some ps} target gs row

def Installed (p : Proc) (line : Line) (op target : String) (args : List String) (code : Array Line) :=
  ∃ row, Placement p.body.size code row ∧ Attached p line op target args row

private theorem excluded (h : (op : String).startsWith "call.permit[") (shape : op :: xs = w :: ys)
    (no : w.toList.take 12 ≠ "call.permit[".toList) : False := by
  rw [(List.cons.inj shape).1] at h
  obtain ⟨_,e⟩ := (Text.startsWith_iff ..).mp h
  exact no (by rw [e]; rfl)

private theorem restricted (words : (line : Line).words = op :: target :: args) (h : op.startsWith "call.permit[") :
    appendStatement resolve records p line = (do
      let ps ← Vive.Core.Syntax.limitFor p op (line.content.before args)
      appendInstruction resolve p {line with content := line.content.asCall target args [], effectLimit := some ps}) := by
  unfold appendStatement
  rw [words]
  split
  case h_11 eq => cases eq
  case h_10 eq =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    simp only [h,if_true,bind_pure]
  all_goals
    rename_i eq
    exact (excluded h eq (by decide)).elim

theorem installed (words : (line : Line).words = op :: target :: args) (perm : op.startsWith "call.permit[")
    (ok : appendStatement resolve records p line = .ok q) :
    Installed p line op target (line.content.before args) q.body := by
  rw [restricted words perm] at ok
  obtain ⟨ps,read,ok⟩ := Result.bind_ok ok
  obtain ⟨gs,g,limits⟩ := inputs_policy_iff.mp read
  obtain ⟨raw,cmd,terms⟩ := Supplied.normalized (target := target) (args := args) line.content
  have ready : ∀ c, line.content.asCall target args [] ≠ .invoke c := by
    cases line.content <;> simp [Vive.Source.Instruction.asCall]
  obtain ⟨xs,x,row,pos,staged⟩ := instruction (target := target) (args := raw) (by exact cmd) (by exact ready) ok
  change Groups ((line.content.asCall target args []).before raw) xs at x
  rw [terms] at x
  have eq := Except.ok.inj ((groups_iff.mpr x).symm.trans (groups_iff.mpr g))
  subst xs
  exact ⟨row,pos,gs,ps,g,limits,staged⟩

private theorem unmarked (st : Vive.Source.statement ws = (none,body)) : ws = body := by
  cases Body.statement_iff.mp st <;> rfl

theorem line (words : (Vive.Source.statement (row : Line).words).2 = op :: target :: args) (perm : op.startsWith "call.permit[")
    (ok : appendLine resolve records p seen row = .ok (q,next)) :
    Installed p row op target (row.content.before args) q.body := by
  unfold appendLine at ok
  cases content : row.content with
  | invoke c =>
    simp only [Line.words,content,Vive.Source.Instruction.words,Body.statement_plain (w := "call") (by decide)] at words
    exact (excluded perm words.symm (by decide)).elim
  | text _ | supplied _ =>
    simp only [content,pure_bind] at ok
    cases e : Vive.Source.statement row.words with
    | mk label ws =>
      rw [e] at words
      change ws = op :: target :: args at words
      subst ws
      simp only [e] at ok
      cases label with
      | none =>
        obtain ⟨_,stmt,h⟩ := Result.bind_ok ok
        cases h
        rw [←content]
        exact installed (unmarked e) perm stmt
      | some name =>
        obtain ⟨_,_,after_⟩ := Result.bind_ok ok
        simp only [Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd] at after_
        split at after_
        · cases after_
        · obtain ⟨_,stmt,h⟩ := Result.bind_ok after_
          cases h
          rw [←content] at stmt ⊢
          have proof := installed (target := target) (args := args) (by exact Supplied.unmarked e) perm stmt
          rw [Supplied.before_unmarked] at proof
          exact proof

/-- Type inference, the permit and the emitted call agree on
    the order of the input slots. -/
def Aligned (p : Proc) (source : Line) (op target : String) (args : List String) (row : Line) :=
    ∃ gs ps, Groups args gs ∧
      (∀ caller : Vive.Frontend.Layouts.Caller, caller.calls (op :: target :: args) = [(target,bundle gs)]) ∧
      (∀ permit ∈ ps, Selected (inputs p gs) op permit) ∧
      row.location = source.location ∧ row.effectLimit = some ps ∧
      ∃ ws, Delivered row target ws ∧
        (Vive.Source.Call.parse ws).operands.getD (formals p) = (inputs p gs).map (actual target p.body.size)

theorem Attached.bindings (h : Attached p source op target args row) : Aligned p source op target args row := by
  obtain ⟨gs,ps,groups,ls,location,policy,used⟩ := h
  refine ⟨gs,ps,groups,?_,selected ls,location,policy,_,used,?_⟩
  · obtain ⟨body,enc,_⟩ := ls
    have mode := (Bool.and_eq_true_iff.mp ((Permissions.encloses _).mpr ⟨body,enc⟩)).1
    have direct : Vive.Source.Call.direct op := by simp [Vive.Source.Call.direct,Text.isPrefixOf_eq,mode]
    exact fun caller => Layouts.Rules.direct (Layouts.directCall_iff.mp direct) caller ⟨gs,groups,rfl⟩
  · rw [applied]

theorem Installed.bindings (h : Installed p source op target args code) :
    ∃ row, Placement p.body.size code row ∧ Aligned p source op target args row := by
  obtain ⟨row,pos,info⟩ := h
  exact ⟨row,pos,info.bindings⟩

end ViveProofs.CoreSyntax.Call.Forwarding
