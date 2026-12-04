-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Invocation
import ViveProofs.CoreSyntax.Call.Body

/-! A labeled parallel instruction records the same worker cuts
    as its unlabeled form. A byte-field inventory leaves the
    entire statement intact when it has no extent operands. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line Slot)
open Vive.Frontend (parallelInputs)
open Vive.Core (ByteFields)
open Vive.Core.Result (bind_ok)
open Vive.Source (statement)
open Vive.Frontend.Body (appendLine)
open Call.Forwarding (atLine)
open CoreSyntax.Physical.Bytes (Needed)

def Form (row : Line) (w : Pair) := (statement row.words).2 = "parallel" :: w.words

theorem textual {x : Vive.Source.Instruction} (h : (statement x.words).2 = "parallel"::args) :
    ∃ raw, x = .text raw := by
  cases x with
  | text t => exact ⟨_,rfl⟩
  | invoke _ => simp [Vive.Source.Instruction.words,Body.statement_plain (w:="call") (by decide)] at h
  | supplied c =>
    have no : c.mode.word ≠ "parallel" := (Call.Supplied.direct c.mode).different _ (by decide) (by decide)
    simp [Vive.Source.Instruction.words,Call.Supplied.statement,Call.Supplied.body,no] at h

private theorem unmarked (h : statement ws = (none,rest)) : ws = rest := by
  cases Body.statement_iff.mp h <;> rfl

theorem attach (ok : appendLine resolve records p seen row = .ok (q,next_)) (raw : Form row w)
    (parsed : Layout w.words w) (names : Physical p) : Routed w p.body.size q.body := by
  obtain ⟨text,mode⟩ := textual raw
  unfold appendLine at ok
  simp only [mode,pure_bind] at ok
  cases e : statement row.words with
  | mk label ws =>
    unfold Form at raw
    rw [e] at raw
    change ws = _ at raw
    subst ws
    simp only [e] at ok
    cases label with
    | none =>
      obtain ⟨_,stmt,h⟩ := bind_ok ok
      cases h
      exact routed (unmarked e) parsed stmt names
    | some key =>
      obtain ⟨_,_,more⟩ := bind_ok ok
      simp only [Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd] at more
      split at more
      · cases more
      · obtain ⟨_,stmt,h⟩ := bind_ok more
        cases h
        have result := routed (step := stmt) rfl parsed names
        exact result

private theorem position (ws : (statement xs).2 = "parallel"::args) : ∃ ls, CoreSyntax.Physical.Bytes.Position xs ls "parallel" args := by
  cases xs with
  | nil => contradiction
  | cons label tail =>
    simp only [statement] at ws
    by_cases tagged : label.endsWith ":"
    · rw [if_pos tagged] at ws
      change tail = _ at ws
      subst tail
      exact ⟨_,.labeled ((Text.endsWith_iff _ _).mp tagged)⟩
    · rw [if_neg tagged] at ws
      obtain ⟨rfl,rfl⟩ := List.cons.inj ws
      exact ⟨_,.direct (mt (Text.endsWith_iff _ ":").mpr tagged)⟩

def Unchanged (fields : List ByteFields) (w : Pair) := fields = [] ∨ ¬Needed w.words

private theorem unedited (no : ¬Needed w.words) (src : Form ln w) :
    ByteFields.resolveLine fields receiver ln = .ok ln := by
  obtain ⟨labels,cmd⟩ := position src
  have edit : CoreSyntax.Physical.Bytes.Operands fields receiver "parallel" w.words none := by
    apply CoreSyntax.Physical.Bytes.operands_iff.mp
    rw [ByteFields.operands?,if_neg (mt CoreSyntax.Physical.Bytes.needed_iff.mp no)]
    rfl
  exact (CoreSyntax.Physical.Bytes.Resolve.operation (fun d => d.different _ (by decide) (by decide) rfl) cmd edit).read

private theorem lifted (src : Form ln w) (lay : Layout w.words w) (same : Unchanged fields w)
    (ok : Vive.Core.problemAt ln.location (do
      let line ← if (fields : List ByteFields).isEmpty then pure ln else ByteFields.resolveLine fields receiver ln
      appendLine resolve records p seen line) = .ok (q,next_)) (slots : Physical p) :
    Routed w p.body.size q.body := by
  have read := Linked.problem_iff.mp ok
  split at read
  · exact attach read src lay slots
  · rcases same with rfl|no
    · contradiction
    rw [unedited no src] at read
    exact attach read src lay slots

theorem step (src : Form ln w) (lay : Layout w.words w) (same : Unchanged fields w)
    (ok : Vive.Frontend.Body.step resolve records fields s ln = .ok t) (slots : Physical s.proc) :
    Routed w s.proc.body.size t.proc.body := by
  unfold Vive.Frontend.Body.step at ok
  simp only [pure_bind,bind_pure] at ok
  split at ok
  case' isTrue =>
    split at ok
    case h_1 args eq =>
      unfold Form at src
      rw [eq,Body.statement_plain (w:="locals") (by decide)] at src
      exact ((by decide : "locals" ≠ "parallel") (List.cons.inj src).1).elim
  all_goals
    obtain ⟨⟨_,_⟩,hit,eq⟩ := bind_ok ok
    cases eq
    have result := lifted (ok:=hit) src lay same slots
    exact result

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
