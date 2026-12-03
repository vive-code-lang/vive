-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Operation.Script

/-!
# Source semantics of a private continuation

Start with the declared operation and the explicitly supplied words.
Each nested call selects its own lexical branch. A shared `both` body
requires identical role occupancy on the two outcomes. A nested return
inherits the outer edge unless an explicit outcome or forwarding
handler selects it. Supplemental header roles travel with the frame.
-/
namespace Vive.Compiler.Correspondence.Operation
open Core


private def endWith : Result (Final c) → Script c p
  | .error why => .unsupported why
  | .ok final => .finish final

private theorem shorter (xs : Array Surface.Operations.Action) : sizeOf xs.toList < sizeOf xs := by cases xs; simp

def sequence (c : Client) (p : Checked) (s : State) (edge : Bool) (idx : Nat) (actions : List Surface.Operations.Action) : Script c p :=
  match actions with
  | .localWord name v :: rest =>
    if (s.read name.text).any (·.live) then .unsupported "local shadows a live role"
    else sequence c p (s.set name.text (.word (.literal v))) edge idx rest
  | .drop _ name :: rest =>
    match s.require name.text with
    | .error why => .unsupported why
    | .ok v =>
      if v.shape.ty == "word" then sequence c p (s.erase name.text) edge idx rest
      else if v.shape.ty == "buffer<word>" then
        .discard name.text v.value (sequence c p (s.erase name.text) edge (idx+1) rest)
      else .unsupported "drop requires a word or word buffer"
  | [.finish _ outcome names] => endWith (publish c s (outcome.getD edge) names)
  | [.forward target args] =>
    match nested c p s target args with
    | .error why => .unsupported why
    | .ok d => .invoke d fun b => endWith (finish c (d.after idx b) b)
  | [.call target args yes no both] =>
    match nested c p s target args with
    | .error why => .unsupported why
    | .ok d =>
      if both.isSome && !d.shared then
        .unsupported "shared body needs equal live roles"
      else .invoke d fun b =>
        let next := d.after idx b
        match no with
        | none => sequence c p next edge (idx+1) yes.toList
        | some bad =>
          if b then sequence c p next edge (idx+1) yes.toList
          else sequence c p next edge (idx+1) bad.toList
  | .exchange _ buffer i word :: rest =>
    match s.require buffer.text,s.require word.text with
    | .ok b,.ok w =>
      if b.shape.ty == "buffer<word>" && w.shape.ty == "word" then
        let state := (s.set buffer.text {b with value := .reply idx 0}).set word.text {w with value := .reply idx 1}
        .item i b.value w.value (sequence c p state edge (idx+1) rest)
      else .unsupported "exchange requires a word buffer and a word"
    | .error why,_ | _,.error why => .unsupported why
  | _ => .unsupported "missing terminal or actions after terminal"
termination_by sizeOf actions
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := shorter yes; omega | have := shorter bad; omega

def continuation (c : Client) (p : Checked) (initial : Dispatch c p) (ok : Bool) :=
  let s := initial.initialReply ok
  match if ok then c.authored.ok else c.authored.err with
  | none => endWith (finish c s ok)
  | some acts => sequence c p s ok 1 acts.toList

def read (c : Client) (p : Checked) : Result (Script c p) := do
  let initial ← first c p
  return .invoke initial (continuation c p initial)

theorem initial (parsed : read c p = .ok plan) (request : Follows env plan [] (.request name args)) :
    ∃ d, first c p = .ok d ∧ name = .procedure d.callee.proc.decl.name ∧ Marked.Fits env d.args args := by
  obtain ⟨d,declared,eq⟩ := Result.bind_ok parsed
  cases eq
  exact ⟨d,declared,request.next .here⟩

/-- With no authored handlers, the declaration executes exactly one
provider operation. Its ordinary reply determines the same outer exit
and the complete returned frame. -/
theorem forwarded (parsed : read c p = .ok plan) (yes : c.authored.ok = none) (no : c.authored.err = none)
    (done : Follows env plan calls (.returned b slots)) :
    ∃ d r f, first c p = .ok d ∧ calls = [r] ∧ r.name = .procedure d.callee.proc.decl.name ∧
      Marked.Fits env d.args r.args ∧ b = r.ok ∧ finish c (d.initialReply r.ok) r.ok = .ok f ∧
      Marked.Fits env f.outputs slots := by
  obtain ⟨d,declared,eq⟩ := Result.bind_ok parsed
  cases eq
  obtain ⟨_,prefix_,here⟩ := done
  cases calls with
  | nil => cases prefix_; contradiction
  | cons r rest =>
    cases prefix_ with
    | invoke called inputs more =>
      have same : continuation c p d r.ok = endWith (finish c (d.initialReply r.ok) r.ok) := by
        simp [continuation,yes,no]
      rw [same] at more
      cases exit_ : finish c (d.initialReply r.ok) r.ok with
      | error e => rw [exit_] at more; cases more; contradiction
      | ok f =>
        rw [exit_] at more
        cases more
        have edge : f.edge = r.ok := by unfold finish at exit_; split at exit_ <;> cases exit_; rfl
        exact ⟨d,r,f,declared,rfl,called,inputs,here.1.trans edge,exit_,here.2⟩

end Vive.Compiler.Correspondence.Operation
