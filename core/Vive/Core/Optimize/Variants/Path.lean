-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.Optimize.Variants.Effect

/-! At a visited PC the solved mask contains the runtime tag. -/
namespace Vive.Core.Optimizer.Variants
open Reference
variable {q : CheckedProc} {i all pc j tags : Nat} {policy : RunPolicy} {s t : Slots}

private theorem routed (here : q.code[pc]? = some (.step op yes no)) (possible : ok = true ∨ CallFrame.canRefuse op)
    (h : Holds i tags s) (b : Holds i all t) (effect : Action.Agrees i s ok t (action i op))
    (kept : CallFrame.keeps {} i ok op → t[i]? = s[i]?) :
    ∃ mask, ((if ok then yes else no),mask) ∈ edges q i all pc tags ∧ Holds i mask t := by
  obtain ⟨mask,refined_,valid⟩ := refined h b effect kept
  refine ⟨mask,?_,valid⟩
  cases ok <;> simp_all [edges]
  split <;> simp

theorem next (h : Holds i tags s) (step : RawStep q policy pc s j t) (valid : Holds i all t) :
    ∃ mask, (j,mask) ∈ edges q i all pc tags ∧ Holds i mask t := by
  cases CallFrame.rawStep step using CallFrame.Step.casesEffect with
  | jump site => exact ⟨tags,by simp [edges,site],h⟩
  | op site raw => exact routed site (CallFrame.ordinary raw) h valid (primitive raw) (CallFrame.primitive_frame raw)
  | other site kind possible same =>
    refine routed site possible h valid ?_ (same i)
    unfold action
    split <;> first | contradiction | trivial

def typed (i all : Nat) (q : CheckedProc) (policy : RunPolicy) (pc : Nat) (s : Slots) (j : Nat) (t : Slots) :=
  RawStep q policy pc s j t ∧ Holds i all t

theorem reached (found : solve q i count = some table)
    (path : Analysis.Visit (typed i (allTags count) q policy) initial pc s)
    (start : Holds i (allTags count) initial) :
    ∃ mask, table[pc]?.join = some mask ∧ Holds i mask s :=
  Analysis.closed_facts_on_visit (Analysis.forward_closed found) start merged (fun h step => next h step.1 step.2) path

def WellFormed (p : Checked) (policy : RunPolicy) (grant : Provider.Supply) (q : CheckedProc) (start : Slots) (i n : Nat) :=
  ∀ pc slots, Provider.History p policy grant q start pc slots → Holds i (allTags n) slots

theorem projected (path : Provider.History p policy grant q start pc s) (well : WellFormed p policy grant q start i n) :
    Analysis.Visit (typed i (allTags n) q policy) start pc s := by
  induction path with
  | entry => exact .entry
  | jump old at_ ih => exact .next (ih well) ⟨.jump at_,well _ _ (.jump old at_)⟩
  | op old at_ raw ih => exact .next (ih well) ⟨.op at_ raw,well _ _ (.op old at_ raw)⟩
  | denied old at_ why ih => exact .next (ih well) ⟨.denied at_ (Provider.mayDeny why),well _ _ (.denied old at_ why)⟩
  | scheduled old at_ obs ih => exact .next (ih well) ⟨.scheduled at_ obs,well _ _ (.scheduled old at_ obs)⟩
  | windowRefused old at_ why ih => exact .next (ih well) ⟨.windowRefused at_,well _ _ (.windowRefused old at_ why)⟩
  | call old at_ prep found body out ih _ =>
    exact .next (ih well) ⟨.call at_ _ _,well _ _ (.call old at_ prep found body out)⟩
  | native old at_ prep found leaf reply ih =>
    exact .next (ih well) ⟨.call at_ _ _,well _ _ (.native old at_ prep found leaf reply)⟩

end Vive.Core.Optimizer.Variants
