-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Reply.Chain

namespace Vive.Compiler.Correspondence.Tasks.Reply
open Core Reference

/-- Outcome visible to the continuation of an authored task scope.
    A returned error constructor is a value in its output cells.
    An ordinary worker refusal takes priority over a launch denial. -/
inductive Outcome where
  | values (fields : List (Option Reference.Value))
  | declined
  | refused

def combine : Outcome → Outcome → Outcome
  | .refused,_ | _,.refused => .refused
  | .declined,_ | _,.declined => .declined
  | .values xs,.values ys => .values (xs ++ ys)

@[simp] theorem refused_left : combine .refused x = .refused := by cases x <;> rfl
@[simp] theorem refused_right : combine x .refused = .refused := by cases x <;> rfl

def classify (marker : Option Reference.Value) (payload : List (Option Reference.Value)) : Outcome :=
  match marker with
  | some (.word code) => if code = 0 then .values payload else if code = 4 then .declined else .refused
  | _ => .refused

theorem classify_append : classify code (xs ++ ys) = combine (classify code xs) (.values ys) := by
  unfold classify
  split
  · split <;> first | rfl | (split <;> rfl)
  · rfl

def fields (slots : Slots) (positions : List Nat) := positions.map (slots[·]!)

theorem Copies.fields {saved : Slots} (c : Copies saved.size args src dst) :
    fields (restoreArgs saved args out) dst = fields out src := by
  induction dst generalizing src with
  | nil => cases src <;> first | rfl | cases c
  | cons i is ih =>
    cases src with
    | nil => cases c
    | cons j js =>
      have hit := indexed (returned := out) (List.cons.inj c).1
      have get : (restoreArgs saved args out)[i]! = out[j]! := by
        simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hit]
      exact (List.cons.injEq ..).mpr ⟨get,ih (List.cons.inj c).2⟩

def Buffer.code (b : Buffer) (slots : Slots) := b.status.elim (Library.word 0) (slots[·]!)

def Buffer.outcome (b : Buffer) (tag : Bool) (slots : Slots) :=
  if tag then classify (b.code slots) (fields slots b.payload) else .refused

def Edge.outcome (b : Buffer) (right : Signature) (values : Frames) : Edge → Outcome
  | .denied => .declined
  | .joined l r => combine (b.outcome l values.left) (right.buffer.outcome r values.right)

theorem Reports.fields (cert : Reports v ports result slots) : fields slots ports = result.map (Atom.get v) := by
  induction ports generalizing result with
  | nil => cases result <;> first | rfl | cases cert
  | cons i is ih =>
    cases result with
    | nil => cases cert
    | cons x xs =>
      have get : slots[i]! = x.get v := by
        simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,cert.head]
      exact (List.cons.injEq ..).mpr ⟨get,ih cert.tail⟩

private theorem left_status {b : Buffer} :
    Atom.get v (b.status.elim (.word 0) .left) = b.code v.left := by
  unfold Buffer.code
  cases b.status <;> rfl

private theorem joined_values {b : Buffer} {s : Signature} :
    ((b.layout s).fields (.joined true true)).map (Atom.get v) =
      fields v.left b.payload ++ fields v.right s.slots := by
  simp [Layout.fields,Buffer.layout,Edge.takeLeft,Edge.takeRight,fields,Function.comp_def,Atom.get]

/-- Reading the compiled status and payload implements the source
    combination rule. All successful values are forwarded, failed
    workers refuse the scope, and a denied launch propagates through
    successfully joined siblings. -/
theorem Reports.outcome {b : Buffer} {s : Signature} {e : Edge}
    (cert : Reports v ((b.layout s).ports n) ((b.layout s).expected e) slots) :
    ((b.layout s).buffer n).outcome true slots = e.outcome b s v := by
  rw [Layout.representation] at cert
  unfold Layout.expected at cert
  have parts := List.cons.inj cert.fields
  change slots[n - (b.layout s).width]! = _ ∧ Reply.fields slots ((b.layout s).buffer n).payload = _ at parts
  change classify slots[n - (b.layout s).width]! _ = _
  rw [parts.1,parts.2]
  cases e with
  | denied => rfl
  | joined l r =>
    cases l <;> cases r
    · rfl
    · simp [Layout.marker,Atom.get,classify,Library.word,Edge.outcome,Buffer.outcome]
    · simp [Layout.marker,Atom.get,classify,Library.word,Edge.outcome,Buffer.outcome]
    · rw [joined_values]
      change classify (Atom.get v (b.status.elim (.word 0) .left)) _ = _
      rw [left_status,classify_append]
      rfl

open Interleaving (noGrants)
open Interleaving.Schedule (run)

variable {a : Scheduler.Activation} {edge : Edge} {rest : Slots} {gate : Partition.Gate p a.frame.proc dir rest.size}
variable {contents : Buffer} {worker : Signature}

/-- A completed pair or unstarted gate produces the specified
    outcome through the actual window call and enclosing return.
    The helper recovers the original root descriptor. The return
    projection preserves the post-worker world. -/
theorem Projection.receives (x : Projection gate (contents.layout worker)) (held : a.held = noGrants)
    (stack : a.stack = []) (possible : edge.possible policy) (time : ticks.length = (x.replies.footer edge).val) :
    let dispatch := standing gate a base pivot banks
    ∃ bs out, run p cfg policy (edge.ready dispatch gate.site values lb rb) w (((first :: ticks) ++ [last]) ++ [finish]) =
        .ok (.returned (.returned true out) noGrants bs,w) ∧
      ((contents.layout worker).buffer (rest.size+2)).outcome true out = edge.outcome contents worker values ∧
      out[0]? = some (Partition.view base) := by
  obtain ⟨bs,out,run_,fields,root⟩ := x.returns (base := base) (pivot := pivot) (banks := banks)
    (first := first) (last := last) (finish := finish) (cfg := cfg) (w := w) (values := values)
    (lb := lb) (rb := rb) held stack possible time
  exact ⟨bs,out,run_,fields.outcome,root⟩

end Vive.Compiler.Correspondence.Tasks.Reply
