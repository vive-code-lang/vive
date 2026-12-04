-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Last

/-! A request is a prefix observation. A maximal behavior is a
    completed result, fault, block, or infinite execution.
    A publication interface interprets the returned physical slots. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

open ViveProofs.Divergence (Configuration)
variable {o : Provider.Oracle σ} {ports : Interface α}

def End.complete : End α → Prop
  | .request .. => False
  | _ => True

def Observation.maximal : Observation α σ → Prop
  | .at_ _ e _ => e.complete
  | .forever _ => True

def End.reads (ports : Interface α) : End α → Option Machine.Stop → Prop
  | .result value,some (.returned ok slots) => ports.publishes value ok slots
  | .fault why,some (.fault msg) => why = msg
  | .blocked,none => True
  | _,_ => False

def Input (q : CheckedProc) (ports : Interface α) (w : World σ) : Configuration σ :=
  ⟨Machine.frame q ports.args,[],w.1,w.2⟩

def Interface.functional (p : Interface α) := ∀ {v w bit slots}, p.publishes v bit slots → p.publishes w bit slots → v = w

theorem End.unique {ports : Interface α} (fixed : ports.functional) (ha : End.reads ports a stop)
    (hb : End.reads ports b stop) : a = b := by
  cases a <;> cases b <;> rcases stop with _|(_|_) <;> try contradiction
  · exact congrArg result (fixed ha hb)
  · exact congrArg fault (ha.trans hb.symm)
  · rfl

theorem seen {e : End α} (complete : e.complete) (h : finite g policy o q ports w e z) :
    ∃ s, Last g policy o (Input q ports w) s z ∧ e.reads ports s := by
  cases e with
  | request => contradiction
  | result v =>
    obtain ⟨bit,out,role,exec⟩ := h
    exact ⟨_,Last.execution exec,role⟩
  | fault why => exact ⟨_,Last.execution (Provider.Interrupted.fault_iff.mp h),rfl⟩
  | blocked => exact ⟨_,Last.stuck h,True.intro⟩

def Covered (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (q : CheckedProc) (ports : Interface α) (w : World σ) :=
  ∀ {bit slots m h}, Provider.Execution g policy o (Machine.frame q ports.args) [] w.1 w.2 (.returned bit slots) m h →
    ∃ v, ports.publishes v bit slots

theorem published (all : Covered g policy o q ports w) (h : Last g policy o (Input q ports w) term z) :
    ∃ e, e.complete ∧ finite g policy o q ports w e z := by
  cases term with
  | none => exact ⟨.blocked,True.intro,h.raw⟩
  | some x =>
    cases x with
    | fault why => exact ⟨.fault why,True.intro,Provider.Interrupted.fault_iff.mpr h.raw⟩
    | returned bit slots =>
      obtain ⟨v,yes⟩ := all h.raw
      exact ⟨.result v,True.intro,bit,slots,yes,h.raw⟩

def Complete (r : Observation α σ → Prop) := ∃ end_, end_.maximal ∧ r end_

def Exclusive (r : Observation α σ → Prop) := ∀ {x y}, x.maximal → y.maximal → r x → r y → x = y

theorem exhaustive (pub : Covered g policy o q ports w) : Complete (reference g policy o q ports w) := by
  rcases Last.exhaustive (o := o) (g := g) (policy := policy) (s := Input q ports w) with ⟨_,_,done⟩|inf
  · obtain ⟨e,complete,hit⟩ := published pub done
    obtain ⟨log,run⟩ := (finite_iff e).mp hit
    exact ⟨.at_ log e _,complete,run⟩
  · obtain ⟨t,run⟩ := infinite_iff.mp inf
    exact ⟨.forever t,True.intro,run⟩

end ViveProofs.Expressions.Behavior
