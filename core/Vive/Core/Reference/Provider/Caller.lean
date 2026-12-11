-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Call
import Vive.Core.Reference.Span
import Vive.Core.Reference.WorkerExecution

/-! A provider execution under a saved caller consists of a standalone
    callee execution and that caller's exact continuation. Returning
    restores argument cells and window parents. A fault unwinds the
    outer frames. The provider observes the same inputs and host state. -/
namespace Vive.Core.Reference.Provider

open Machine
open ParallelReturn (withCaller resumeCaller unwind advance_with_caller)

theorem Step.under (step : Step p policy oracle f stack m host n k) (saved : Continuation) (tail : List Continuation) :
    Step p policy oracle f (stack ++ saved :: tail) m host (withCaller saved tail n) k := by
  cases step with
  | ordinary raw => exact .ordinary (by rw [advance_with_caller,raw]; rfl)
  | foreign call =>
    cases call with
    | dispatch site prepared found native reply => exact .foreign (.dispatch site prepared found native reply)

theorem Step.under_iff :
    Step p policy oracle f (stack ++ saved :: tail) m host n k ↔
      ∃ inner, Step p policy oracle f stack m host inner k ∧ withCaller saved tail inner = n := by
  constructor
  · intro step
    cases step with
    | ordinary raw =>
      rw [advance_with_caller] at raw
      cases actually : Machine.advance p policy f stack m <;> simp [actually,Except.map] at raw
      exact ⟨_,.ordinary actually,raw⟩
    | foreign call =>
      cases call with
      | dispatch site prepared found native reply => exact ⟨_,.foreign (.dispatch site prepared found native reply),rfl⟩
  · rintro ⟨_,one,rfl⟩; exact one.under saved tail

/-- Resume after an ordinary answer, or release suspended owners after
    an explicit fault. A fault keeps its original diagnostic. -/
def Continues (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (saved : Continuation)
    (tail : List Continuation) (answer : Stop) (m : Memory) (host : σ)
    (result : Stop) (mem : Memory) (final : σ) : Prop :=
  match answer with
  | .returned ok slots => Execution p policy oracle (resumeCaller saved ok slots) tail m host result mem final
  | .fault why => result = .fault why ∧ mem = unwind (saved :: tail) m ∧ final = host

theorem Execution.under (first : Execution p policy oracle f stack m host answer mid k)
    (rest : Continues p policy oracle saved tail answer mid k result mem final) :
    Execution p policy oracle f (stack ++ saved :: tail) m host result mem final := by
  induction first with
  | next step _ ih => exact .next (step.under saved tail) (ih rest)
  | @stop _ _ _ _ answer _ _ step =>
    have moved := step.under saved tail
    cases answer with
    | returned => exact .next moved rest
    | fault => obtain ⟨rfl,rfl,rfl⟩ := rest; exact .stop moved

private theorem decompose (actual : Execution p policy oracle f whole m host result mem final)
    (hasCaller : whole = stack ++ saved :: tail) :
    ∃ answer mid k, Execution p policy oracle f stack m host answer mid k ∧
      Continues p policy oracle saved tail answer mid k result mem final := by
  induction actual generalizing stack with
  | stop step =>
    rw [hasCaller] at step
    obtain ⟨inner,one,edge⟩ := Step.under_iff.mp step
    cases inner with
    | next => cases edge
    | stop outcome after =>
      cases outcome <;> cases edge
      exact ⟨_,_,_,.stop one,rfl,rfl,rfl⟩
  | next step rest ih =>
    rw [hasCaller] at step
    obtain ⟨inner,one,edge⟩ := Step.under_iff.mp step
    cases inner with
    | next g ks _ =>
      cases edge
      obtain ⟨_,_,_,run,cont⟩ := ih rfl
      exact ⟨_,_,_,.next one run,cont⟩
    | stop outcome after =>
      cases outcome <;> cases edge
      exact ⟨_,_,_,.stop one,rest⟩

theorem Execution.under_iff :
    Execution p policy oracle f (stack ++ saved :: tail) m host result mem final ↔
      ∃ answer mid k, Execution p policy oracle f stack m host answer mid k ∧
        Continues p policy oracle saved tail answer mid k result mem final :=
  ⟨fun run => decompose run rfl, fun ⟨_,_,_,first,rest⟩ => first.under rest⟩

/-- Remaining execution after one concrete instruction. -/
def After (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (n : Next) (host : σ)
    (result : Stop) (mem : Memory) (final : σ) : Prop :=
  match n with
  | .stop tag after => result = tag ∧ mem = after ∧ final = host
  | .next f stack after => Execution p policy oracle f stack after host result mem final

theorem Execution.first :
    Execution p policy oracle f stack m host result mem final ↔
      ∃ n k, Step p policy oracle f stack m host n k ∧ After p policy oracle n k result mem final := by
  constructor
  · intro h; cases h with
    | stop last => exact ⟨_,_,last,rfl,rfl,rfl⟩
    | next step rest => exact ⟨_,_,step,rest⟩
  · rintro ⟨n,_,step,tail⟩
    cases n with
    | stop => obtain ⟨rfl,rfl,rfl⟩ := tail; exact .stop step
    | next => exact .next step tail

theorem Execution.after (raw : Machine.advance p policy f stack m = .ok n) :
    Execution p policy oracle f stack m host result mem final ↔ After p policy oracle n host result mem final := by
  rw [first]
  constructor
  · rintro ⟨_,_,edge,tail⟩
    cases edge with
    | ordinary run => cases Except.ok.inj (raw.symm.trans run); exact tail
    | foreign call => exact (call.no_ordinary _ _ raw).elim
  · intro rest; exact ⟨_,_,.ordinary raw,rest⟩

/-- Ordinary instructions determine the next state without consulting the provider. -/
theorem Execution.after_span (span : Span p policy n x y) :
    After p policy oracle x host result mem final ↔ After p policy oracle y host result mem final := by
  induction span with
  | nil => rfl
  | next h _ ih => exact (Execution.after h).trans ih

end Vive.Core.Reference.Provider
