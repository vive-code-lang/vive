-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Mark

/-! Obtain the final raw reply of a checked shared-cell wrapper
    inside a scheduled invocation tree. A refusal that revisits
    the native site contributes no synchronization mark. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval Observe Selection)
open Interleaving.Hosted (Driver)
open Dialogue (Exchange)
variable {d : Driver σ}

open SharedCell (Resident Available)
open SharedCell.Edit (Endpoint)
open Dialogue (visible)
variable {id : UInt64} {op : SharedCell.Operation}

def received (op : SharedCell.Operation) (id : UInt64) (item : Value) (out : Effect) : Exchange :=
  ⟨.external op.symbol,op.raw id item false,out.ok,out.slots⟩

theorem accepts {c : SharedCell.Binding p q op} (law : SharedCell.Supply c (oracle d) bank id item)
    (start : ∀ h, Available op (bank h) id) : op.answers (oracle d) id item := by
  intro m h out k call
  exact SharedCell.responds c.profile (law.publish _ _ _ _ call)
    (SharedCell.Operation.transported (start h) (c.transport (law.send _ _ _ _ call))).1

private theorem supported (s : op.answers (oracle d) id item) : op.answers (port d) id item := by
  intro m h out k reply
  obtain ⟨⟨orig,before,r,after,issued,rfl⟩,_⟩ := real reply
  exact s _ _ r _ issued

private theorem ignores (again : op.retry) (no : out.ok = false) : reported (received op id item out) = [] := by
  cases op <;> try contradiction
  all_goals unfold received; rw [no]
  · rename_i wait
    change wait = true at again
    rw [again]; rfl
  · rfl

theorem attempted (call : op.attempt (port d) id item m start n out log) :
    ∃ memory, port d (.external op.symbol) (op.raw id item false) memory start out log := by
  induction call with
  | stop reply _ => exact ⟨_,reply⟩
  | again retry_ failed no tail ih =>
    have same := (real failed).2
    have skip := ignores (id := id) (item := item) retry_ no
    unfold received at skip
    rw [skip,List.append_nil] at same
    rwa [same] at ih

theorem shared (f : Endpoint p dst op) (r : Selection p f.name)
    (answers : op.answers (oracle d) id item)
    (actual : run d p policy f.proc (op.args id item) log tag slots) :
    ∃ m h out k, oracle d (.external op.symbol) (op.raw id item false) m h out k ∧
      log = reported (received op id item out) ∧ (op.retry → out.ok) ∧
      visible f.proc.decl.args.length (.returned tag slots) = op.outcome id (op.receive item out) out.ok := by
  have raw := r.replay f.found (by simp [f.ordinary]) quiet actual {}
  obtain ⟨n,out,t,reply,_⟩ := (f.binding.body.effects (SharedCell.Operation.answers_ready (supported answers))).mp ⟨_,raw,rfl⟩
  obtain ⟨_,done_⟩ := attempted t
  obtain ⟨⟨_,_,_,_,sent,rfl⟩,marked⟩ := real done_
  exact ⟨_,_,_,_,sent,marked,t.terminal,reply⟩

theorem visible_prefix {expected : Slots} (seen : visible expected.size (.returned tag vals) = .returned ok expected) :
    tag = ok ∧ Prefix expected vals := by
  obtain ⟨_,eq,contents⟩ := SharedCell.reveal seen
  cases eq
  exact ⟨rfl,contents⟩

abbrev Publication (p : Checked) (d : Driver σ) := Provider.Supplies p (oracle d) Dialogue.Published

theorem Publication.sends (abi : Publication p d) (c : SharedCell.Binding p q op)
    (absent : op.receives = none) : op.answers (oracle d) id item := by
  intro _ _ _ _ sent
  exact SharedCell.responds c.profile (abi _ _ _ c.body.found c.body.external_ _ _ _ _ _ sent)
    (fun _ loc _ => by rw [absent] at loc; cases loc)

end Vive.Core.Reference.Library.TaskGroup.Scheduled
