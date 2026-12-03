-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Peeling
import ViveProofs.Renderer.Peeling.Called
import ViveProofs.Renderer.Target.Workers

/-! The original source and the selected physical C worker correspond
    with either compiler profile. The ordinary unit witnesses source
    agreement, and its hot counterpart witnesses the peeled layout. -/
namespace ViveProofs.Renderer.Peeling
open Vive.Core Native Reference
open Vive.C.Scalar
open Vive.C.Scalar.Preprocessor
open Vive.Compiler.Rendered.Peeling (Selected Closed Open)
open Native.ScalarC.Hosted (Supplies catalog)
open Renderer.Optimization (Inputs Completed)

theorem active (c : Selected action proof) (macros : Macros) :
    Vive.C.Scalar.Preprocessor.active macros c.original = some (if speed macros then c.hot else c.unit) := by
  cases flag : speed macros
  · exact Target.active_unit flag c.picked
  · exact Target.active_unit flag c.active

private theorem call_iff (c : Selected action proof) (macros : Macros)
    (linked : Worker.resolve c.unit.definitions sym = some w) (sized : Declared w store) :
    (∃ n, Target.call macros c.original sym n store = .returned ok dest) ↔
      ∃ n, Program.invoke c.unit.definitions sym n store = .returned ok dest := by
  simp only [Target.call,active]
  cases speed macros
  · simp only [Bool.false_eq_true,↓reduceIte,Control.invoke,Control.returned]
  simpa only [↓reduceIte,Control.invoke,Control.returned] using called_iff (ok := ok) (out := dest) c.paired linked sized

private theorem exec_iff (c : Selected action proof) (macros : Macros)
    (linked : Worker.resolve c.unit.definitions sym = some w) (sized : Declared w store) :
    Target.exec macros c.original sym store service st ok dest final ↔ Hosted.Linked c.unit sym store service st ok dest final := by
  simp only [Target.exec,active,Option.some.injEq,exists_eq_left',← Control.linked_iff]
  cases speed macros
  · rfl
  exact linked_iff c.paired linked sized

theorem closed_to_c (c : Closed p l root) (input : Inputs c.proof args) (init : Groups.Initial c.proof store args)
    (sized : Declared c.proof.image.root.worker store) (done : Completed p c.proof.original policy args m out final)
    (macros : Macros) :
    final = m ∧ ∃ n ok dest, Target.call macros c.original (l.toModule.symbol root) n store = .returned ok dest ∧
      Groups.Represents c.proof out ok dest := by
  obtain ⟨mem,n,ok,dest,run_,seen⟩ := Groups.source_to_c c.proof input init done
  obtain ⟨k,got⟩ := (call_iff c macros (Groups.root_resolved _) sized).mpr ⟨n,run_⟩
  exact ⟨mem,k,ok,dest,got,seen⟩

theorem closed_to_source (c : Closed p l root) (input : Inputs c.proof args) (init : Groups.Initial c.proof store args)
    (sized : Declared c.proof.image.root.worker store)
    (ran : Target.call macros c.original (l.toModule.symbol root) n store = .returned ok dest)
    (policy : RunPolicy) (m : Memory) :
    ∃ out, Completed p c.proof.original policy args m out m ∧ Groups.Represents c.proof out ok dest := by
  obtain ⟨_,got⟩ := (call_iff c macros (Groups.root_resolved _) sized).mp ⟨n,ran⟩
  exact Groups.c_to_source c.proof input init got policy m

theorem hosted_to_c (c : Open p l root) (input : Inputs c.proof.chain args)
    (init : Hosted.Initial c.proof store args) (sized : Declared c.proof.chain.image.root.worker store)
    (host : Supplies (catalog p) service)
    (done : Hosted.Original p root policy service args m st obs endMem final) (macros : Macros) :
    endMem = m ∧ ∃ ok dest, Target.exec macros c.original (l.toModule.symbol root) store service st ok dest final ∧
      Hosted.Represents c.proof obs ok dest := by
  simpa only [exec_iff c macros (Groups.root_resolved c.proof.chain.image) sized] using Hosted.source_to_c c.proof input init host done

theorem hosted_to_source (c : Open p l root) (input : Inputs c.proof.chain args)
    (init : Hosted.Initial c.proof store args) (sized : Declared c.proof.chain.image.root.worker store)
    (host : Supplies (catalog p) service)
    (ran : Target.exec macros c.original (l.toModule.symbol root) store service st ok dest final)
    (policy : RunPolicy) (m : Memory) :
    ∃ out, Hosted.Original p root policy service args m st out m final ∧ Hosted.Represents c.proof out ok dest :=
  Hosted.c_to_source c.proof input init host ((exec_iff c macros (Groups.root_resolved c.proof.chain.image) sized).mp ran) policy m

end ViveProofs.Renderer.Peeling
