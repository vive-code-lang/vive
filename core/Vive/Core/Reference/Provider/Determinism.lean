-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Call

/-!
# Where two serial invocations can disagree

Starting from the same frame, memory and host state, both executions
follow the same ordinary steps. Distinct completed answers require a
shared prefix reaching a prepared native call with different replies
from its two oracles. The oracles may be partial or stateful.
-/
namespace Vive.Core.Reference.Provider
open Machine

def Agree (first second : Oracle σ) :=
  ∀ {leaf args mem h a b u v}, first leaf args mem h a u → second leaf args mem h b v → a = b ∧ u = v

def Functional (oracle : Oracle σ) := Agree oracle oracle

theorem closed_functional : Functional (closed : Oracle σ) := fun h _ => h.elim

inductive Conflict (p : Checked) (policy : RunPolicy) (first second : Oracle σ) :
    Frame → List Continuation → Memory → σ → Prop where
  | reply (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
      (pre : prepareCall f.slots args windows = .ok (some (actual,parents)))
      (found : findProc p name = .ok callee) (native : callee.decl.nativeLeaf = some leaf)
      (left : first leaf actual m h a u) (right : second leaf actual m h b v) (diff : ¬ (a = b ∧ u = v)) :
      Conflict p policy first second f ks m h
  | later (left : Step p policy first f ks m h (.next next stack middle) u)
      (right : Step p policy second f ks m h (.next next stack middle) u)
      (rest : Conflict p policy first second next stack middle u) : Conflict p policy first second f ks m h

theorem Conflict.disagrees (h : Conflict p policy first second f ks m host) : ¬ Agree first second := by
  intro same
  induction h with
  | reply _ _ _ _ left right diff => exact diff (same left right)
  | later _ _ _ ih => exact ih

theorem Call.comparison {policy : RunPolicy}
    (left : Call p one f ks m h x u) (right : Call p two f ks m h y v) :
    (x = y ∧ u = v) ∨ Conflict p policy one two f ks m h := by
  cases left with
  | dispatch site pre found leaf a =>
    cases right with
    | dispatch at_ prepared resolved native b =>
      cases Option.some.inj (site.symm.trans at_)
      cases Option.some.inj (Except.ok.inj (pre.symm.trans prepared))
      cases Except.ok.inj (found.symm.trans resolved)
      cases Option.some.inj (leaf.symm.trans native)
      have compare {z : NativeLeaf} {args : Slots} {o r : Effect}
          (_ : one z args m h o u) (_ : two z args m h r v) := Classical.em (o = r ∧ u = v)
      rcases compare a b with ⟨rfl,rfl⟩ | different
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr (.reply site pre found leaf a b different)

theorem Step.comparison (left : Step p policy one f ks m h x u) (right : Step p policy two f ks m h y v) :
    (x = y ∧ u = v) ∨ Conflict p policy one two f ks m h := by
  cases left <;> cases right
  case ordinary.ordinary a b => exact .inl ⟨Except.ok.inj (a.symm.trans b),rfl⟩
  case foreign.ordinary call ran => exact (call.no_ordinary _ _ ran).elim
  case ordinary.foreign ran call => exact (call.no_ordinary _ _ ran).elim
  case foreign.foreign a b => exact a.comparison b

theorem Execution.comparison (left : Execution p policy one f ks m h x n u) (right : Execution p policy two f ks m h y r v) :
    (x = y ∧ n = r ∧ u = v) ∨ Conflict p policy one two f ks m h := by
  induction left generalizing y r v with
  | stop a =>
    cases right with
    | stop b =>
      rcases a.comparison b with ⟨same,state⟩ | conflict
      · cases same
        exact .inl ⟨rfl,rfl,state⟩
      · exact .inr conflict
    | next b _ =>
      rcases a.comparison b with ⟨same,_⟩ | conflict
      · cases same
      · exact .inr conflict
  | next a _ ih =>
    cases right with
    | stop b =>
      rcases a.comparison b with ⟨same,_⟩ | conflict
      · cases same
      · exact .inr conflict
    | next b rest =>
      rcases a.comparison b with ⟨same,rfl⟩ | conflict
      · cases same
        exact (ih rest).imp_right (.later a b ·)
      · exact .inr conflict

theorem Execution.agree (ok : Agree one two) (left : Execution p policy one f ks m h x n u)
    (right : Execution p policy two f ks m h y r v) : x = y ∧ n = r ∧ u = v :=
  (left.comparison right).resolve_right fun conflict => conflict.disagrees ok

theorem Execution.unique (functional : Functional oracle) (left : Execution p policy oracle f ks m h x n u)
    (right : Execution p policy oracle f ks m h y r v) : x = y ∧ n = r ∧ u = v :=
  Execution.agree (one := oracle) (two := oracle) functional left right

end Vive.Core.Reference.Provider
