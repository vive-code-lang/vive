-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Staging
import ViveProofs.CoreSyntax.Body.Label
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
    (ok : appendInstruction resolve p line = .ok q) :
    Emitted p.body.size line target args q.body := by
  unfold appendInstruction at ok
  rw [words] at ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨ln,read,ok⟩ := Result.bind_ok ok
  unfold resolveCall at read
  obtain ⟨⟨_,_⟩,_,read⟩ := Result.bind_ok read
  obtain ⟨_,_,read⟩ := Result.bind_ok read
  cases read
  have h := append (p := p) (callee := target) (args := args) (by exact words) ok
  exact h

def Attached (p : Proc) (line : Line) (op target : String) (args : List String) (row : Line) :=
  ∃ gs ps, Groups (before args) gs ∧ Limits ((inputs p gs).map Prod.fst) op ps ∧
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
      let ps ← callLimit p op args
      appendInstruction resolve p {line with content := "call" :: target :: args, effectLimit := some ps}) := by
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
    Installed p line op target args q.body := by
  rw [restricted words perm] at ok
  obtain ⟨ps,read,ok⟩ := Result.bind_ok ok
  obtain ⟨gs,g,limits⟩ := policy_iff.mp read
  obtain ⟨xs,x,row,pos,staged⟩ := instruction (target := target) (args := args) rfl ok
  have eq := Except.ok.inj ((groups_iff.mpr x).symm.trans (groups_iff.mpr g))
  subst xs
  exact ⟨row,pos,gs,ps,g,limits,staged⟩

private theorem unmarked (st : Vive.Source.statement ws = (none,body)) : ws = body := by
  cases Body.statement_iff.mp st <;> rfl

theorem line (words : (Vive.Source.statement (row : Line).words).2 = op :: target :: args) (perm : op.startsWith "call.permit[")
    (ok : appendLine resolve records p seen row = .ok (q,next)) :
    Installed p row op target args q.body := by
  unfold appendLine at ok
  cases content : row.content with
  | invoke c =>
    simp only [Line.words,content,Vive.Source.Instruction.words,Body.statement_plain (w := "call") (by decide)] at words
    exact (excluded perm words.symm (by decide)).elim
  | text _ =>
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
        exact installed (unmarked e) perm stmt
      | some name =>
        obtain ⟨_,_,after_⟩ := Result.bind_ok ok
        simp only [Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd] at after_
        split at after_
        · cases after_
        · obtain ⟨_,stmt,h⟩ := Result.bind_ok after_
          cases h
          have proof := installed (target := target) (args := args) rfl perm stmt
          exact proof

/-- Type inference, the permit and the emitted call agree on
    the order of the input slots. -/
def Aligned (p : Proc) (source : Line) (op target : String) (args : List String) (row : Line) :=
    ∃ gs ps, Groups (before args) gs ∧
      (∀ caller : Vive.Frontend.Layouts.Caller, caller.calls (op :: target :: before args) = [(target,bundle gs)]) ∧
      (∀ permit ∈ ps, Selected (inputs p gs) op permit) ∧
      row.location = source.location ∧ row.effectLimit = some ps ∧
      ∃ rest, row.words = "call" :: target :: rest ∧
        (Vive.Source.Call.parse (before rest)).operands.getD (formals p) = (inputs p gs).map (actual target p.body.size)

theorem Attached.bindings (h : Attached p source op target args row) : Aligned p source op target args row := by
  obtain ⟨gs,ps,groups,ls,location,policy,rest,words,same⟩ := h
  refine ⟨gs,ps,groups,?_,selected ls,location,policy,rest,words,?_⟩
  · obtain ⟨body,enc,_⟩ := ls
    have mode := (Bool.and_eq_true_iff.mp ((Permissions.encloses _).mpr ⟨body,enc⟩)).1
    exact fun caller => Layouts.Rules.direct (Layouts.directCall_iff.mp (by simp [Vive.Source.Call.direct,mode]))
      caller ⟨gs,groups,rfl⟩
  · rw [same,applied]

theorem Installed.bindings (h : Installed p source op target args code) :
    ∃ row, Placement p.body.size code row ∧ Aligned p source op target args row := by
  obtain ⟨row,pos,info⟩ := h
  exact ⟨row,pos,info.bindings⟩

end ViveProofs.CoreSyntax.Call.Forwarding
