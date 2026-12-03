-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Target
import ViveProofs.Renderer.Target.Unit
import ViveProofs.Renderer.Hosted
import ViveProofs.Renderer.Groups
import ViveProofs.Renderer.Control

/-! Interpret the selected unit with its original label names. The
    selection theorem applies to each macro environment agreeing
    with the checked profile. The source may use a relational host. -/
namespace ViveProofs.Renderer.Target
open Vive.Core Native Reference
open Vive.C.Scalar
open Vive.C.Scalar.Preprocessor
open Vive.Compiler.Rendered.Target (Closed Open Selected)
open Native.ScalarC.Hosted (Supplies catalog)
open Renderer.Optimization (Inputs Completed)

theorem unit (c : Selected fast action proof) (flags : speed macros = fast) :
    action = .ok c.original ∧ active macros c.original = some c.unit :=
  ⟨c.emitted,active_unit flags c.picked⟩

def call (macros : Macros) (u : Vive.C.TranslationUnit) (symbol : String) (n : Nat) (store : Store) : Program.State :=
  match active macros u with
  | some chosen => Control.invokePhysical chosen.definitions symbol n store
  | none => .undefined

def exec (macros : Macros) (u : Vive.C.TranslationUnit) (symbol : String) (store : Store)
    (service : Vive.C.Scalar.Foreign.Host σ) (st : σ) (ok : Bool) (dest : Store) (final : σ) :=
  ∃ chosen, active macros u = some chosen ∧
    Control.Physical chosen.definitions service
      (Program.start chosen.definitions symbol store (Worker.physical chosen.definitions)) st ok dest final

private theorem call_iff (c : Selected fast action proof) (flags : speed macros = fast) :
    call macros c.original sym n store = .returned ok dest ↔ Program.invoke c.unit.definitions sym n store = .returned ok dest := by
  rw [call,(unit c flags).2,Control.invoke,Control.returned]

private theorem exec_iff (c : Selected fast action proof) (flags : speed macros = fast) :
    exec macros c.original sym store service st ok dest final ↔ Hosted.Linked c.unit sym store service st ok dest final := by
  simp only [exec,(unit c flags).2,Option.some.injEq,exists_eq_left']
  exact Control.linked_iff.symm

theorem closed_to_c (c : Closed fast p l root) (flags : speed macros = fast) (input : Inputs c.proof args)
    (init : Groups.Initial c.proof store args) (done : Completed p c.proof.original policy args m out final) :
    final = m ∧ ∃ n ok dest, call macros c.original (l.toModule.symbol root) n store = .returned ok dest ∧
      Groups.Represents c.proof out ok dest := by
  simpa only [call_iff c flags] using Groups.source_to_c c.proof input init done

theorem closed_to_source (c : Closed fast p l root) (flags : speed macros = fast) (input : Inputs c.proof args)
    (init : Groups.Initial c.proof store args) (ran : call macros c.original (l.toModule.symbol root) n store = .returned ok dest)
    (policy : RunPolicy) (m : Memory) :
    ∃ out, Completed p c.proof.original policy args m out m ∧ Groups.Represents c.proof out ok dest :=
  Groups.c_to_source c.proof input init ((call_iff c flags).mp ran) policy m

theorem hosted_to_c (c : Open fast p l root) (flags : speed macros = fast) (input : Inputs c.proof.chain args)
    (init : Hosted.Initial c.proof store args) (host : Supplies (catalog p) service)
    (done : Hosted.Original p root policy service args m st obs endMem final) :
    endMem = m ∧ ∃ ok dest, exec macros c.original (l.toModule.symbol root) store service st ok dest final ∧
      Hosted.Represents c.proof obs ok dest := by
  simpa only [exec_iff c flags] using Hosted.source_to_c c.proof input init host done

theorem hosted_to_source (c : Open fast p l root) (flags : speed macros = fast) (input : Inputs c.proof.chain args)
    (init : Hosted.Initial c.proof store args) (host : Supplies (catalog p) service)
    (ran : exec macros c.original (l.toModule.symbol root) store service st ok dest final)
    (policy : RunPolicy) (m : Memory) :
    ∃ out, Hosted.Original p root policy service args m st out m final ∧ Hosted.Represents c.proof out ok dest :=
  Hosted.c_to_source c.proof input init host ((exec_iff c flags).mp ran) policy m

end ViveProofs.Renderer.Target
