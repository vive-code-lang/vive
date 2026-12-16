-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Origin
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Borrow

/-! Identify a resident receiver by its lexical binding. If the
    collection came from a member, identify the earlier prefix that
    lent this member from a whole or partitioned record. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Residents
open Core Reference
open Frame.Order.Serial (Entry Visit)

inductive Parent (x : Query) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (v : Visit σ) : Reference.Value → Prop
  | child (named : p.script.childBounds? worker.proc.decl x.receiver = some window)
      (opened : Frame.Order.Serial.Issued a p policy oracle worker lo first (openChild dst window) y n)
      (before : Visit.Before p.graph policy oracle a.prior v)
      (accepted : a.ok = true) (read : liveAt a.slots dst = .ok item) :
      Parent x p policy oracle worker v (material item)
  | direct (home : Capture.operand p.script x.receiver = .ok (.reg src)) (read : liveAt v.slots src = .ok item) :
      Parent x p policy oracle worker v (material item)
  | member (place : x.receiver.splitOn "." = key::fields) (home : Capture.operand p.script key = .ok (.reg src))
      (begin_ : Capture.operationAt p.script x.first = .ok i) (seen : old.here p policy oracle worker i)
      (before : Visit.Before p.graph policy oracle old v)
      (field : FieldLoan.InRecord p old.slots src fields val ∨ FieldLoan.Follows p old.slots src fields val) :
      Parent x p policy oracle worker v val

theorem Origin.parent {σ : Type} {p : Frame.Order.Program} {worker : Entry σ} {at_ : Visit σ}
    {policy : RunPolicy} {oracle : Provider.Oracle σ}
    (source : Origin x p worker.proc first src) (width : Width worker) (now : at_.here p policy oracle worker first)
    (held : liveAt at_.slots src = .ok raw) : Parent x p policy oracle worker at_ (material raw) := by
  cases source with
  | child named step =>
    obtain ⟨y,n,op,edge⟩ := step.site
    obtain ⟨a,issue,rest⟩ := now.previous step.order op step.forward (Nat.le_refl first)
    exact .child named issue (rest.before issue) (issue.accepted (of_decide_eq_true edge))
      ((rest.kept step.stable).symm.trans held)
  | direct home => exact .direct home held
  | field place named start route step =>
    obtain ⟨old,item,here,before,selected,kept⟩ := step.previous width now
    rw [Except.ok.inj (held.symm.trans kept)]
    refine .member place named start here before ?_
    rcases route with ⟨rfl,fields⟩ | path
    · exact .inl (FieldLoan.InRecord.of_read fields selected)
    · exact .inr ((FieldLoan.Follows.read path).mpr selected)

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
