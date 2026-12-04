-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Choices
import ViveProofs.Scheduling.Admission.Dynamic.External.Evaluation
import ViveProofs.Scheduling.Admission.Dynamic.Enumeration.Tree

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Dynamic.Enumeration (scan Inventory Covers Stable Rows)
open Dynamic.History (pack packed marker sequence)

abbrev Output (σ : Type) := Option Packet × Memory × σ

/-- The original lexical text, its initial arguments and its
    supplier suffice to explore the admissible results. -/
structure Invocation (σ : Type) where
  program : Result Lexical.Borrowed.Program
  name : String
  poll : Poller σ
  policy : RunPolicy
  args : Actuals
  memory : Memory
  host : σ

namespace Invocation
variable (q : Invocation σ)

def response (b r : Bits) (out : Output σ) :=
  ∃ src, q.program = .ok src ∧ (source src q.policy (settled q.poll)).produces q.name q.args
    (q.memory,b,q.host) out.1 (out.2.1,r,out.2.2)

def grants (choices : List Bool) (out : Output σ) :=
  ∃ src, q.program = .ok src ∧ (sourceWith src q.policy sequence (settled q.poll)).produces q.name q.args
    (q.memory,choices,q.host) out.1 (out.2.1,[],out.2.2)

def Total := ∀ b, ∃ r out, q.response b r out

theorem response_iff : q.response b r out ↔ ∃ choices, b = pack choices r ∧ q.grants choices out := by
  constructor
  · rintro ⟨src,eq,run⟩
    obtain ⟨choices,tape,go⟩ := proposed_iff.mp run
    exact ⟨choices,tape,src,eq,go⟩
  · rintro ⟨choices,tape,src,eq,go⟩
    exact ⟨src,eq,proposed_iff.mpr ⟨choices,tape,go⟩⟩

theorem total_cover : q.Total ↔ Covers (fun xs => ∃ out, q.grants xs out) [] := by
  rw [Enumeration.compact]
  constructor
  · intro all_ b
    obtain ⟨r,out,ans⟩ := all_ b
    obtain ⟨xs,eq,grants_⟩ := q.response_iff.mp ans
    exact ⟨xs,r,eq,out,grants_⟩
  · intro all_ b
    obtain ⟨xs,r,eq,out,grants_⟩ := all_ b
    exact ⟨r,out,q.response_iff.mpr ⟨xs,eq,grants_⟩⟩

/-- Evaluate the original program with a finite list of
    proposed grants. A result uses every proposal exactly once. -/
def attempt (tries fuel : Nat) (xs : List Bool) : Option (Output σ) := do
  let p ← q.program.toOption
  let (_,v,n,r,k) ← evaluateWith sequence p q.policy q.poll fuel tries q.name q.args (q.memory,xs,q.host)
  if r.isEmpty then some (v,n,k) else none

theorem extracts : q.attempt tries fuel xs = some out ↔
    ∃ p log, q.program = .ok p ∧ evaluateWith sequence p q.policy q.poll fuel tries q.name q.args
      (q.memory,xs,q.host) = some (log,out.1,out.2.1,[],out.2.2) := by
  cases src : q.program <;> simp [attempt,src,Except.toOption,bind,Option.bind]
  rename_i p
  cases h : evaluateWith sequence p q.policy q.poll fuel tries q.name q.args (q.memory,xs,q.host)
  · simp
  rename_i hit
  obtain ⟨log,v,n,r,k⟩ := hit
  obtain ⟨v',n',k'⟩ := out
  cases r <;> simp [governed, Stored, Prod.mk.injEq]

theorem offered (hit : q.attempt tries fuel xs = some out) : q.grants xs out := by
  obtain ⟨_,_,src,run⟩ := q.extracts.mp hit
  exact ⟨_,src,evaluatedWith run⟩

theorem enough (hit : q.grants xs out) : ∃ n, ∀ tries ≥ n, Stable (q.attempt tries) xs := by
  obtain ⟨p,src,value⟩ := hit
  obtain ⟨n,ample_⟩ := Probe.bounded (Lexical.SmallStep.returns_iff.mpr value)
  refine ⟨n,fun k ok => ?_⟩
  have seen_ : (Probe.finite p q.policy q.poll sequence k).produces q.name q.args (q.memory,xs,q.host) out.1 (out.2.1,[],out.2.2) :=
    Lexical.SmallStep.returns_iff.mp (ample_ k ok)
  obtain ⟨t,log,run⟩ := Lexical.Borrowed.Program.evaluate_iff.mp seen_
  obtain ⟨cap,big⟩ := (Lexical.Borrowed.Program.sound run).enough
  exact ⟨cap,fun i le => Option.isSome_iff_exists.mpr ⟨out,q.extracts.mpr ⟨p,log,src,big i le⟩⟩⟩

end Invocation

end ViveProofs.Scheduling.Admission.Dynamic.External
