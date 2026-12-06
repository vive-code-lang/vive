-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Intervals
import Vive.Compiler.Correspondence.Joint
import Vive.Compiler.Correspondence.Lifetimes

/-! On a serial prefix that has crossed an authored instruction,
    recover its original inputs, its exact result and the physical
    actions that followed it in this evaluation. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference

private theorem SourceTick.performed {p : Program} (tick : SourceTick p q policy i s before j t log)
    (last : log = before ++ [sample]) (moved : i ≠ j) (site : p.read i = some (.step op y n))
    (outcome : sample.status = ok) : Performs p.graph q.decl policy s op sample ok t := by
  cases tick with
  | stay | localTransfer => contradiction
  | jump src => rw [src] at site; cases site
  | act src one =>
    cases Option.some.inj (src.symm.trans site)
    have eq := List.append_cancel_left last
    cases eq
    rw [one.status] at outcome
    cases outcome
    exact one

namespace Serial
variable {σ : Type}

structure Action (σ : Type) where
  prior : Visit σ
  physical : Op
  yes : Nat
  no : Nat
  event : Event
  ok : Bool
  slots : Slots
  mem : Memory
  host : σ

structure Issued (a : Action σ) (p : Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (first last : Nat) (op : Op) (y n : Nat) : Prop where
  here : a.prior.here p policy oracle worker first
  step : worker.proc.code[a.prior.pc]? = some (.step a.physical a.yes a.no)
  match_ : Homes.matchesOp (Homes.known worker.proc a.prior.pc) op a.physical
  source : Performs p.graph worker.proc.decl policy a.prior.slots op a.event a.ok a.slots
  ran : Performs p.graph worker.proc.decl policy a.prior.slots a.physical a.event a.ok a.slots
  effect : EffectOf p.graph policy oracle a.event a.prior.mem a.prior.host a.mem a.host
  next : first < (if a.ok then y else n) ∧ (if a.ok then y else n) ≤ last

inductive Interior (a : Action σ) (p : Program) (q : CheckedProc) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (first last : Nat) : Slots → List Event → Memory → σ → Prop where
  | start : Interior a p q policy oracle first last a.slots (a.prior.events++[a.event]) a.mem a.host
  | act (rest : Interior a p q policy oracle first last s log m h)
      (reached : Reached p q i pc) (within : first < i ∧ i ≤ last)
      (source : ∃ j, first < j ∧ j ≤ last ∧ SourceTick p q policy i s log j out (log++[e]))
      (fetched : q.code[pc]? = some (.step op y n))
      (step : Performs p.graph q.decl policy s op e ok out) (effect : EffectOf p.graph policy oracle e m h mem host) :
      Interior a p q policy oracle first last out (log++[e]) mem host

variable {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ} {worker : Entry σ}
  {a : Action σ} {slots : Slots} {m : Memory} {op : Op}

theorem Joint.previous {first : Nat} (at_ : Joint p policy oracle worker i pc slots log m h)
    (order : Increasing p first last) (site : p.read first = some (.step op y n))
    (lo : first < i) (hi : i ≤ last) :
    ∃ a, Issued a p policy oracle worker first last op y n ∧
      Interior a p worker.proc policy oracle first last slots log m h := by
  induction at_ with
  | first => omega
  | @jump i priorPC priorSlots log before state dest end_ prior fetch source pair at_ ih =>
    obtain ⟨base,le⟩ := order.previous source lo hi
    by_cases start : i = first
    · subst i
      obtain ⟨_,_,_,eq,_⟩ := pair (Nat.ne_of_lt lo) _ _ _ site
      simp [fetch] at eq
    · exact ih (by omega) (by omega)
  | @act i priorPC priorSlots log before state phys yes no event ok out after host end_ prior fetch ran effect source pair at_ ih =>
    obtain ⟨base,le⟩ := order.previous source lo hi
    by_cases start : i = first
    · subst i
      have moved := Nat.ne_of_lt lo
      have choice := source.chose rfl moved site
      rw [ran.status] at choice
      have performed := source.performed rfl moved site ran.status
      obtain ⟨_,_,_,eq,match_⟩ := pair moved _ _ _ site
      cases Option.some.inj (eq.symm.trans fetch)
      let a := Action.mk ⟨priorPC,priorSlots,log,before,state⟩ phys yes no event ok out after host
      exact ⟨a,⟨prior,fetch,match_,performed,ran,effect,choice ▸ And.intro lo hi⟩,.start⟩
    · obtain ⟨a,issued,history⟩ := ih (by omega) (by omega)
      exact ⟨a,issued,.act history prior.reached ⟨by omega,by omega⟩ ⟨_,lo,hi,source⟩ fetch ran effect⟩

theorem Issued.accepted (issue : Issued a p policy oracle worker first last op y n) (failure : n ≤ first ∨ last < n) :
    a.ok = true := by
  have range := issue.next
  cases h : a.ok <;> simp_all; omega

theorem Interior.effects (history : Interior a p q policy oracle first last slots log m h) :
    ∃ suffix, a.prior.events ++ (a.event::suffix) = log ∧ Effects p.graph policy oracle suffix a.mem a.host m h := by
  induction history with
  | start => exact ⟨[],rfl,.nil⟩
  | act _ _ _ _ _ _ effect ih =>
    obtain ⟨xs,seen,past⟩ := ih
    exact ⟨xs++[_],by simp only [←seen,List.append_assoc,List.cons_append],past.append (.cons effect .nil)⟩

theorem Interior.before (history : Interior a p worker.proc policy oracle first last slots log m h)
    (issue : Issued a p policy oracle worker first last op y n) :
    Visit.Before p.graph policy oracle a.prior ⟨pc,slots,log,m,h⟩ := by
  induction history with
  | start => exact Visit.Before.one issue.effect
  | act _ _ _ _ _ _ effect ih => exact ih.trans (Visit.Before.one effect)

/-- Transport a predicate on the slots and memory through the
    subsequent actions satisfying the interval condition. -/
theorem Interior.carries (history : Interior a p q policy oracle first last slots log m h)
    (pass : Throughout p q first last test) (prop : Slots → Memory → Prop) (start : prop a.slots a.mem)
    (next : ∀ {op s e ok t mem state n host}, test op = true → Performs p.graph q.decl policy s op e ok t →
      EffectOf p.graph policy oracle e mem state n host → prop s mem → prop t n) : prop slots m := by
  induction history with
  | start => exact start
  | act _ at_ within _ get act effect ih => exact next (pass.preserves at_ within.1 within.2 get) act effect ih

theorem Interior.kept (history : Interior a p q policy oracle first last slots log m h)
    (pass : Throughout p q first last (Homes.stable · dst)) : liveAt slots dst = liveAt a.slots dst := by
  refine history.carries pass (fun s _ => liveAt s dst = liveAt a.slots dst) rfl ?_
  intro _ _ _ _ _ _ _ _ _ safe run _ held
  exact (Lifetime.unchanged (key:=.reg dst) run safe).trans held

theorem Interior.retained (history : Interior a p q policy oracle first last slots log m h)
    (keep : (Lifetime.mk (.reg dst) (.reg dst) first last).Retained p q) : liveAt slots dst = liveAt a.slots dst := by
  induction history with
  | start => rfl
  | act _ _ within tick _ _ _ ih =>
    obtain ⟨_,lo,hi,src⟩ := tick
    exact (keep.keeps src within ⟨lo,hi⟩).trans ih

end Serial
end Vive.Compiler.Correspondence.Frame.Order
