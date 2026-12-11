-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Worker
import ViveProofs.Renderer.Floating.Group.Run
import Vive.Compiler.RenderedFloating

/-!
# Full outcomes from a mixed group's entry

The inputs are supplied in the declared root slots. A permitted
IEEE platform refines the source at every step, including through
the suspended call stack. A reference return and a parsed C return
then coincide at identical fuel, with the exact bits in the final
objects. Forward groups always produce a return within their
computed budget. The budget includes nested activations.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Vive.C.Scalar (Store)
open Native.FloatingC.Group (Image)
open Vive.C.Floating (Platform)
open Vive.C.Floating.Program (resolve)
open Arithmetic.Floating (Prediction Completion)
open Arithmetic.Floating.Sequence (Choose)
open Flow (Trail Deterministic)

variable {p : Checked} {u : Vive.C.TranslationUnit}
variable {pc j : Nat} {store : Store}

open Vive.C.Scalar (Status)
variable {c : Image p name sym u}

abbrev Arguments (c : Image p name sym u) := Flow.Arguments c.root.view
abbrev AtRoot (c : Image p name sym u links) := Here c.root

abbrev observe (c : Image p name sym u) (host : Platform) (args : Slots) (fuel : Nat) :=
  Vive.C.Floating.Program.worker (resolve u.definitions) host c.worker (initial c.worker args) fuel

abbrev Prefix (c : Image p name sym u) (policy : RunPolicy) (choose : Choose) (m : Memory) (args : Slots) (fuel : Nat) :=
  Agreement c policy choose m (Machine.frame c.proc args) [] fuel c.budget

abbrev Steps (c : Image p name sym u) (policy : RunPolicy) (choose : Choose) (m : Memory)
    (used : Nat) (args : Slots) (pc : Nat) (out : Slots) :=
  Trail p policy choose m used (Machine.frame c.proc args) [] (Frame c.root pc out) []

abbrev Paired (c : Image p name sym u) (policy : RunPolicy) (m : Memory) (host : Platform)
    (choose : Choose) (args : Slots) (fuel : Nat) :=
  Prefix c policy choose m args fuel (observe c host args fuel)

theorem issued (c : Image p name sym u) (valid : Arguments c args) (model : Compatible c platform choose) (fuel : Nat) :
    Paired c policy m platform choose args fuel :=
  simulate (begin valid) model fuel

theorem issued_required (c : Image p name sym u) (valid : Arguments c args) (model : Requires c platform) (fuel : Nat) :
    Paired c policy m platform Prediction.permitted args fuel :=
  issued c valid (.of_required model) fuel

theorem issued_reference (c : Image p name sym u) (valid : Arguments c args) (fuel : Nat) :
    Paired c policy m canonical Prediction.reference args fuel :=
  issued c valid .reference fuel

theorem issued_bits (c : Image p name sym u) (raw : c.primitives = []) (valid : Arguments c args) (fuel : Nat) :
    Paired c policy m platform Prediction.reference args fuel :=
  issued c valid (.raw raw) fuel

theorem issued_unique (c : Image p name sym u) (one : c.singleResult)
    (valid : Arguments c args) (target : Requires c platform) (fuel : Nat) :
    Paired c policy m platform Prediction.reference args fuel :=
  issued c valid (.unique one target) fuel

theorem Paired.of_return (h : Paired c policy m host Prediction.reference args fuel)
    (ret : Machine.exec p policy fuel (Machine.frame c.proc args) [] m = .ok (.returned ok out, m)) :
    ∃ j store, observe c host args fuel = .returned ok store ∧ AtRoot c j out store ∧
      Typed.Parameters p.records c.proc.decl (c.proc.decl.liveOnExit ok) out := by
  have det : Deterministic Prediction.reference := fun _ _ h => h
  unfold Paired at h
  generalize ran : observe c host args fuel = status at h ⊢
  cases h with
  | running trace _ _ =>
    have exhausted := trace.exec det 0
    rw [Nat.zero_add, ret, Machine.exec] at exhausted
    contradiction
  | returned used trace site here =>
    have eq := trace.exact det site used
    cases Except.ok.inj (eq.symm.trans ret)
    exact ⟨_, _, rfl, here, here.outputs site⟩

theorem Paired.of_native {state : α} (h : Paired c policy m host choose args fuel)
    (ret : observe c host args fuel = .returned ok store) :
    ∃ j out, AtRoot c j out store ∧ Typed.Parameters p.records c.proc.decl (c.proc.decl.liveOnExit ok) out ∧
      Completion p policy oracle (Machine.frame c.proc args) [] m state (.returned ok out) m state ∧
      (Deterministic choose → Machine.exec p policy fuel (Machine.frame c.proc args) [] m = .ok (.returned ok out, m)) := by
  unfold Paired at h
  rw [ret] at h
  cases h with
  | returned bound trace site here =>
    exact ⟨_, _, here, here.outputs site, trace.complete site, fun det => trace.exact det site bound⟩

theorem Paired.terminates (pair : Paired c policy m host choose args fuel)
    (fwd : c.Forward) (enough : c.budget ≤ fuel) :
    ∃ ok st, observe c host args fuel = .returned ok st := by
  unfold Paired at pair
  generalize result : observe c host args fuel = status at pair ⊢
  cases pair with
  | running _ _ unfinished => exact (Nat.not_lt.mpr enough (unfinished fwd)).elim
  | returned => exact ⟨_, _, rfl⟩

abbrev FileCertificate (files : Vive.Source.Files) (name : String) :=
  Floating.FileCertificate files name Vive.Compiler.RenderedFloating.Group.Issued

def certifyFile (files : Vive.Source.Files) (name : String) : Result (FileCertificate files name) :=
  certifyFileWith Vive.Compiler.RenderedFloating.Group.inspect files name

end ViveProofs.Renderer.Floating.Group
