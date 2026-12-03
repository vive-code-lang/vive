-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Observation

/-! Compare the original selected graph with the active physical
    worker, both with closed providers and with a shared service.
    Observation ignores the compiler's private cached words. -/
namespace ViveProofs.Renderer.Motion
open Vive.Core Native Reference
open Vive.C.Scalar
open Vive.C.Scalar.Scoped (frame)
open Vive.C.Scalar.Preprocessor (Macros)
open Vive.Compiler.Rendered.Motion (Closed Open)
open Native.ScalarC.Hosted (Supplies catalog)
open Renderer.Optimization (Completed)
open Profiles (WorkerAt)
variable {h : Worker}

abbrev closedWorker (c : Closed p l root) := c.proof.image.root.worker
abbrev openWorker (c : Open p l root) := c.proof.chain.image.root.worker

theorem closed_found (c : Closed p l root) (macros : Macros) : ∃ h, WorkerAt c macros (l.toModule.symbol root) h :=
  Profiles.found c macros (Groups.root_resolved c.proof.image)

theorem hosted_found (c : Open p l root) (macros : Macros) : ∃ h, WorkerAt c macros (l.toModule.symbol root) h :=
  Profiles.found c macros (Groups.root_resolved c.proof.chain.image)

theorem closed_to_c (c : Closed p l root) (current : WorkerAt c macros (l.toModule.symbol root) h)
    (input : Optimization.Inputs c.proof args) (bound : Inputs (closedWorker c) xs)
    (init : Groups.Initial c.proof ((closedWorker c).storage xs) args)
    (done : Completed p c.proof.original policy args m out final) :
    final = m ∧ ∃ n ok dest, Target.call macros c.original (l.toModule.symbol root) n (h.storage xs) = .returned ok dest ∧
      Groups.Represents c.proof out ok dest := by
  obtain ⟨mem,n,ok,dest,ran,seen⟩ := Groups.source_to_c c.proof input init done
  obtain ⟨t,proj,k,got⟩ := (call_iff c macros current (Groups.root_resolved _) bound).mp ⟨n,ran⟩
  exact ⟨mem,k,ok,t,got,observed (proj.symm ▸ seen)⟩

theorem closed_to_source (c : Closed p l root) (current : WorkerAt c macros (l.toModule.symbol root) h)
    (input : Optimization.Inputs c.proof args) (bound : Inputs (closedWorker c) xs)
    (init : Groups.Initial c.proof ((closedWorker c).storage xs) args)
    (ran : Target.call macros c.original (l.toModule.symbol root) n (h.storage xs) = .returned ok dest)
    (policy : RunPolicy) (m : Memory) :
    ∃ out, Completed p c.proof.original policy args m out m ∧
      Groups.Represents c.proof out ok dest := by
  obtain ⟨_,got⟩ := (call_iff c macros current (Groups.root_resolved _) bound).mpr ⟨dest,rfl,n,ran⟩
  obtain ⟨out,ran_,result⟩ := Groups.c_to_source c.proof input init got policy m
  exact ⟨out,ran_,observed result⟩

theorem hosted_to_c (c : Open p l root) (current : WorkerAt c macros (l.toModule.symbol root) h)
    (input : Optimization.Inputs c.proof.chain args) (bound : Inputs (openWorker c) xs)
    (init : Hosted.Initial c.proof ((openWorker c).storage xs) args) (host : Supplies (catalog p) service)
    (done : Hosted.Original p root policy service args m st obs endMem final) :
    endMem = m ∧ ∃ ok dest, Target.exec macros c.original (l.toModule.symbol root) (h.storage xs) service st ok dest final ∧
      Hosted.Represents c.proof obs ok dest := by
  obtain ⟨mem,ok,dest,ran,seen⟩ := Hosted.source_to_c c.proof input init host done
  obtain ⟨t,proj,got⟩ := (exec_iff c macros current (Groups.root_resolved _) bound).mp ran
  exact ⟨mem,ok,t,got,published (proj.symm ▸ seen)⟩

theorem hosted_to_source (c : Open p l root) (current : WorkerAt c macros (l.toModule.symbol root) h)
    (input : Optimization.Inputs c.proof.chain args) (bound : Inputs (openWorker c) xs)
    (init : Hosted.Initial c.proof ((openWorker c).storage xs) args) (host : Supplies (catalog p) service)
    (ran : Target.exec macros c.original (l.toModule.symbol root) (h.storage xs) service st ok dest final)
    (policy : RunPolicy) (m : Memory) :
    ∃ out, Hosted.Original p root policy service args m st out m final ∧
      Hosted.Represents c.proof out ok dest := by
  have hit := (exec_iff c macros current (Groups.root_resolved _) bound).mpr ⟨dest,rfl,ran⟩
  obtain ⟨out,ran_,result⟩ := Hosted.c_to_source c.proof input init host hit policy m
  exact ⟨out,ran_,published result⟩

end ViveProofs.Renderer.Motion
