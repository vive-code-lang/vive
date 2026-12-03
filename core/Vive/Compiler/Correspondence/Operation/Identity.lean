-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Operation.Reader
import Vive.Compiler.Correspondence.Marked.Retention

/-!
# Identity of an operation's root view

Start with the root carried in the declaration's entry frame. At each
provider handoff, check which formal the source identifies as the root,
which value it receives and whether its implementation retains that
formal. The new symbolic name then denotes the same physical value on
either reply. A buffer exchange or discharge keeps the root in place.
-/
namespace Vive.Compiler.Correspondence.Operation
open Core Reference Marked

def rootPosition (s : Surface.Operations.Signature) := (roleAt s s.root).getD 0

def Dispatch.root (d : Dispatch c p) := rootPosition d.callee.sig

def Script.tracks {c : Client} {p : Checked} (idx : Nat) (value : Atom) : Script c p → Bool
  | .unsupported _ => false
  | .finish f => decide (Binding.mk (rootPosition c.frame) value ∈ f.outputs)
  | .discard _ _ next | .item _ _ _ next => next.tracks (idx+1) value
  | .invoke d next =>
    decide (Binding.mk d.root value ∈ d.args) && preservesInput p d.callee.proc.decl.name d.root &&
    (next true).tracks (idx+1) (.reply idx d.root) && (next false).tracks (idx+1) (.reply idx d.root)

/-- Each direct call of the continuation uses the same original
root on entry and both ordinary exits. -/
inductive Carries (v : Value) : Script c p → List Exchange → Script c p → Prop where
  | here : Carries v plan [] plan
  | invoke (input : r.args[d.root]! = some v) (reply : r.returned[d.root]! = some v)
      (tail : Carries v (next r.ok) calls rest) : Carries v (.invoke d next) (r :: calls) rest
  | item (tail : Carries v next calls rest) : Carries v (.item i buf x next) (r :: calls) rest
  | discard (tail : Carries v next calls rest) : Carries v (.discard name x next) (r :: calls) rest

/-- The current prepared provider request, or the public return frame. -/
def Script.held {c : Client} (v : Value) : Script c p → Observation → Prop
  | .invoke d _, .request _ args => args[d.root]! = some v
  | .finish _, .returned _ slots => slots[rootPosition c.frame]! = some v
  | _,_ => True

private theorem present {args : Slots} {i : Nat} (live : args[i]! = some v) : i < args.size := by
  by_cases h : i < args.size
  · exact h
  rw [getElem!_neg args i h] at live
  contradiction

private theorem atPoint {plan : Script c p} (match_ : plan.matches env point)
    (track : plan.tracks idx x) (live : x.value env = some v) : plan.held v point := by
  cases plan <;> cases point <;> try trivial
  · exact (match_.2 _ (of_decide_eq_true track)).trans live
  · simp only [Script.tracks,Bool.and_eq_true,decide_eq_true_eq] at track
    exact (match_.2 _ track.1.1.1).trans live

theorem Taken.carries {plan rest : Script c p} (taken : Taken env plan calls rest)
    (track : plan.tracks idx x) (live : x.value env = some v)
    (suffix_ : env.calls.drop idx = calls) (kept : ∀ r ∈ calls, r.retains p)
    (current : rest.matches env point) : Carries v plan calls rest ∧ rest.held v point := by
  induction taken generalizing idx x with
  | here => exact ⟨.here,atPoint current track live⟩
  | @invoke next calls _ d r name inputs more ih =>
    simp only [Script.tracks,Bool.and_eq_true,decide_eq_true_eq] at track
    obtain ⟨⟨⟨root,checked⟩,yes⟩,no⟩ := track
    have input : r.args[d.root]! = some v := (inputs _ root).trans live
    have reply := (kept r (List.mem_cons_self ..) _ _ name checked (present input)).trans input
    have at_ : env.calls[idx]? = some r := by simpa using congrArg List.head? suffix_
    have now : (Atom.reply idx d.root).value env = some v := by simpa [Atom.value,at_] using reply
    have remaining : env.calls.drop (idx+1) = calls := by simpa using congrArg List.tail suffix_
    have tracked : (next r.ok).tracks (idx+1) (.reply idx d.root) := by cases r.ok <;> assumption
    obtain ⟨tail,held⟩ := ih tracked now remaining (fun r h => kept r (.tail _ h)) current
    exact ⟨.invoke input reply tail,held⟩
  | item _ _ _ _ ih | discard _ _ _ ih =>
    have next := congrArg List.tail suffix_
    simp at next
    obtain ⟨tail,held⟩ := ih (idx := idx+1) track live next (fun r h => kept r (.tail _ h)) current
    first | exact ⟨.item tail,held⟩ | exact ⟨.discard tail,held⟩

def Certificate.retains {c : Client} (cert : Certificate c p q) :=
  cert.plan.tracks 0 (.input (rootPosition c.frame))

variable {policy : RunPolicy}

theorem Certificate.identity (cert : Certificate c p q) (kept : cert.retains)
    (arity : args.size = q.decl.args.length) (live : args[rootPosition c.frame]! = some v)
    (seen : Observes p policy oracle q 0 (entrySlots q args) m h calls point n k) :
    ∃ rest, Taken ⟨entrySlots q args,calls⟩ cert.plan calls rest ∧ rest.matches ⟨entrySlots q args,calls⟩ point ∧
      Carries v cert.plan calls rest ∧ rest.held v point := by
  obtain ⟨rest,taken,allowed⟩ := cert.follows arity seen
  have hold : (Atom.input (rootPosition c.frame)).value ⟨entrySlots q args,calls⟩ = some v := by
    simp only [Atom.value]
    rw [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left (present live),←CallInventory.value_eq_join,live]
  exact ⟨rest,taken,allowed,taken.carries kept hold rfl seen.retainsInputs allowed⟩

theorem Certificate.originalRoot (cert : Certificate c p q) (kept : cert.retains)
    (arity : args.size = q.decl.args.length) (live : args[rootPosition c.frame]! = some v)
    (seen : Provider.Execution p policy oracle (Machine.frame q args) [] m h (.returned b out) n k) :
    out[rootPosition c.frame]! = some v := by
  obtain ⟨calls,body⟩ := Marked.History.ofExecution seen
  obtain ⟨rest,_,matches_,_,held⟩ := cert.identity kept arity live body
  cases rest <;> first | exact held | contradiction

end Vive.Compiler.Correspondence.Operation

