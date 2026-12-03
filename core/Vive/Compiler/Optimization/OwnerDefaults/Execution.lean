-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Allocation

/-! Apply every selected default plan in one execution. Fresh storage
    may have arbitrary contents determined at the instant of allocation.
    New differences compose with any number of older live owners. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Reference Machine
variable {plan : Plan} {g : Checked}

abbrev Supply (σ : Type) := Frame → List Continuation → Memory → σ → Contents

def exec (plan : Plan) (data : Supply Unit) (g : Checked) (policy : RunPolicy) :
    Nat → Frame → List Continuation → Memory → Result (Stop × Memory)
  | 0, f, ks, m => Machine.exec g policy 0 f ks m
  | fuel+1, f, ks, m => do
    match ← OwnerDefaults.advance plan (data f ks m ()) g policy f ks m with
    | .stop out mem => return (out,mem)
    | .next next stack mem => exec plan data g policy fuel next stack mem

theorem Valid.exec (valid : Valid plan g) (linked : Linked g f ks) (pair : Aligned g f ks t ts) (fuel : Nat) :
    Machine.exec g policy fuel f ks m = OwnerDefaults.exec plan data g policy fuel t ts m := by
  induction fuel generalizing f ks t ts m with
  | zero => rfl
  | succ fuel ih =>
    have both := valid.step linked pair (policy := policy) (m := m) (data := data t ts m ())
    simp only [Machine.exec,OwnerDefaults.exec]
    generalize ran : Machine.advance g policy f ks m = a at both ⊢
    generalize OwnerDefaults.advance plan (data t ts m ()) g policy t ts m = b at both ⊢
    cases both with
    | error => rfl
    | ok h =>
      cases h with
      | stop => rfl
      | next more => exact ih (linked.advance ran) more

inductive Step (plan : Plan) (data : Supply σ) (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (f : Frame) (ks : List Continuation) (m : Memory) (host : σ) : Next → σ → Prop where
  | ordinary (ran : OwnerDefaults.advance plan (data f ks m host) g policy f ks m = .ok next) :
    Step plan data g policy oracle f ks m host next host
  | foreign (call : Provider.Call g oracle f ks m host next final) :
    Step plan data g policy oracle f ks m host next final

inductive Execution (plan : Plan) (data : Supply σ) (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Frame → List Continuation → Memory → σ → Stop → Memory → σ → Prop where
  | stop (last : Step plan data g policy oracle f ks m host (.stop out mem) final) :
    Execution plan data g policy oracle f ks m host out mem final
  | next (first : Step plan data g policy oracle f ks m host (.next t ts mid) state)
      (rest : Execution plan data g policy oracle t ts mid state out mem final) :
    Execution plan data g policy oracle f ks m host out mem final

private theorem Together.left (t : Together r (.ok a) v) : ∃ b, v = .ok b ∧ r a b := by
  cases t with | ok h => exact ⟨_,rfl,h⟩

theorem Linked.provider (h : Linked g f ks) (step : Provider.Step g policy oracle f ks m host out final) :
    LinkedNext g out := by
  cases step with
  | ordinary ran => exact h.advance ran
  | foreign c => cases c; exact h

theorem Valid.forward (valid : Valid plan g) (linked : Linked g f ks) (pair : Aligned g f ks t ts)
    (ran : Provider.Step g policy oracle f ks m host out final) :
    ∃ dest, Step plan data g policy oracle t ts m host dest final ∧ Matching g out dest := by
  cases ran with
  | foreign h =>
    obtain ⟨_,call,same⟩ := pair.provider h
    exact ⟨_,.foreign call,same⟩
  | ordinary r =>
    have both := valid.step linked pair (policy := policy) (m := m) (data := data t ts m host)
    rw [r] at both
    obtain ⟨_,ok,same⟩ := both.left
    exact ⟨_,.ordinary ok,same⟩

theorem Valid.backward (valid : Valid plan g) (linked : Linked g f ks) (pair : Aligned g f ks t ts)
    (ran : Step plan data g policy oracle t ts m host out final) :
    ∃ dest, Provider.Step g policy oracle f ks m host dest final ∧ Matching g dest out := by
  cases ran with
  | foreign h =>
    obtain ⟨_,call,same⟩ := pair.flip.provider h
    exact ⟨_,.foreign call,same.flip⟩
  | ordinary r =>
    have both := valid.step linked pair (policy := policy) (m := m) (data := data t ts m host)
    rw [r] at both
    obtain ⟨_,ok,same⟩ := both.flip.left
    exact ⟨_,.ordinary ok,same.flip⟩

theorem Valid.executed (valid : Valid plan g) (linked : Linked g f ks) (pair : Aligned g f ks t ts) :
    Provider.Execution g policy oracle f ks m host out mem final ↔
      Execution plan data g policy oracle t ts m host out mem final := by
  constructor
  · intro run
    induction run generalizing t ts with
    | stop last =>
      obtain ⟨_,step,match_⟩ := valid.forward linked pair last
      cases match_
      exact .stop step
    | next first _ ih =>
      obtain ⟨_,step,match_⟩ := valid.forward linked pair first
      cases match_ with | next h => exact .next step (ih (linked.provider first) h)
  · intro run
    induction run generalizing f ks with
    | stop last =>
      obtain ⟨_,step,match_⟩ := valid.backward linked pair last
      cases match_
      exact .stop step
    | next first _ ih =>
      obtain ⟨_,step,match_⟩ := valid.backward linked pair first
      cases match_ with | next h => exact .next step (ih (linked.provider step) h)

end Vive.Compiler.Optimization.OwnerDefaults
