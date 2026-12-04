-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Trace
import ViveProofs.Renderer.Floating.Header

/-!
# VC-007 · Complete mixed integer and floating C workers

`certifyFile` checks the entire parsed worker in its rendered unit
against the typed selected procedure from the captured source. At
each fuel the two machines share the sequence of taken edges and
their physical slot contents. A return agrees on the status and
declared parameter types. With deterministic IEEE results, a Core
return also gives a matching C return at the same fuel.

The numerical premises concern the operations in the worker body.
For a worker whose operations inspect only the encoding, `issued_bits`
works with any platform. `linked` composes the parsed runtime header
with the procedure's actual numerical operations. A forward graph
has an all-input termination bound equal to its instruction count.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar (Status Store)
open Vive.C.Floating (Worker Platform)
open FloatingC.Flow (Image Issued)
open Arithmetic (AtPhysicalFrame)
open Arithmetic.Floating (Prediction Completion successor reachable_floating)
open Arithmetic.Floating.Sequence (Choose)

variable {c : Image p name symbol generated} {pc : Nat} {slots : Slots} {store : Store}

abbrev Arguments (c : Image p name symbol generated openCalls) := FrameOccupancy.Composition.Inputs p.records c.proc.decl

abbrev observe (c : Image p name symbol generated) (host : Platform) (args : Slots) (fuel : Nat) :=
  Vive.C.Floating.runWorker c.definition.text host c.worker.address fuel (initial c.worker args)

abbrev Paired (c : Image p name symbol generated) (policy : RunPolicy) (m : Memory) (host : Platform)
    (choose : Choose) (args : Slots) (fuel : Nat) :=
  Agreement c policy choose m 0 (entrySlots c.proc args) fuel (observe c host args fuel)

theorem enter {c : Image p name symbol generated openCalls} (valid : Arguments c args) : Here c 0 (entrySlots c.proc args) (initial c.worker args) := by
  have literals : Typed.Literals c.proc.decl := by unfold Typed.Literals; intros; trivial
  have active := Typed.Active.enter (policy := {}) c.typed (.enter c.selected) valid literals
  exact ⟨c.body.starts, .of_active c.typed active, .start (Space.enter (indexed c.definition) c.body.shape.1 valid),
    WordNarrow.Frame.entry valid.arity⟩

theorem issued (c : Image p name symbol generated) (valid : Arguments c args) (model : Contract platform choose) (fuel : Nat) :
    Paired c policy m platform choose args fuel := by
  simp only [Paired, observe, Vive.C.Floating.runWorker, c.definition.parsed, c.body.entry]
  exact simulate (enter valid) model fuel

theorem observe_agrees (agrees : Agrees c.worker a b) : observe c a args fuel = observe c b args fuel := by
  simp only [observe, Vive.C.Floating.runWorker, c.definition.parsed]
  exact same_run agrees fuel

/-- Simulation of each finite prefix, with the chosen NaNs stored at
    the producing instruction. The numerical assumptions are limited
    to the primitives present in the selected worker. -/
theorem issued_required (c : Image p name symbol generated) (valid : Arguments c args) (model : Requires c.worker platform) (fuel : Nat) :
    Paired c policy m platform Prediction.permitted args fuel := by
  obtain ⟨_, satisfies, agrees⟩ := model.witness
  unfold Paired
  rw [← observe_agrees agrees]
  exact issued c valid satisfies fuel

theorem issued_reference (c : Image p name symbol generated) (valid : Arguments c args) (fuel : Nat) :
    Paired c policy m canonical Prediction.reference args fuel :=
  issued c valid reference_contract fuel

theorem issued_bits (c : Image p name symbol generated) (raw : c.primitives = []) (valid : Arguments c args) (fuel : Nat) :
    Paired c policy m platform Prediction.reference args fuel := by
  unfold Paired
  rw [← observe_agrees (Agrees.of_empty raw canonical platform)]
  exact issued_reference c valid fuel

theorem issued_unique (c : Image p name symbol generated) (one : c.worker.singleResult)
    (valid : Arguments c args) (target : Requires c.worker platform) (fuel : Nat) :
    Paired c policy m platform Prediction.reference args fuel := by
  unfold Paired
  rw [← observe_agrees (Agrees.unique one target)]
  exact issued_reference c valid fuel

theorem linked (c : Image p name symbol generated) (binding : FloatingC.Flow.Link c profile header) (order : Bool)
    (host : Header.Required binding.header.library c.worker platform) (valid : Arguments c args) (fuel : Nat) :
    Paired c policy m (binding.header.library.link order platform) Prediction.permitted args fuel :=
  issued_required c valid (Header.required_link binding.header.valid order host) fuel

theorem Here.outputs {c : Image p name symbol generated openCalls} (h : Here c pc slots store) (ret : c.proc.code[pc]? = some (.ret ok)) :
    Typed.Parameters p.records c.proc.decl (c.proc.decl.liveOnExit ok) slots := by
  obtain ⟨visited, _, named, state⟩ := h.physical
  have rule := Typed.local_rule c.typed visited ret
  simp only [Typed.context, named, Option.getD_some] at rule
  cases rule with
  | ret haveOut => exact state.returned haveOut

theorem Paired.of_stop (h : Paired c policy m host Prediction.reference args fuel)
    (ret : Machine.exec p policy fuel (Machine.frame c.proc args) [] m = .ok (outcome, final)) :
    ∃ ok out j store, outcome = .returned ok out ∧ final = m ∧ observe c host args fuel = .returned ok store ∧
      Here c j out store ∧ Typed.Parameters p.records c.proc.decl (c.proc.decl.liveOnExit ok) out := by
  have det : Deterministic Prediction.reference := fun _ _ h => h
  unfold Paired at h
  generalize ran : observe c host args fuel = status at h ⊢
  cases h with
  | running trace here =>
    have exhausted := trace.exec det 0
    rw [Nat.zero_add] at exhausted
    change Machine.exec _ _ _ (frameAt _ _ _) _ _ = _ at ret
    rw [ret, Machine.exec] at exhausted
    contradiction
  | returned bound trace site here =>
    have eq := trace.exact det site bound
    cases Except.ok.inj (eq.symm.trans ret)
    exact ⟨_, _, _, _, rfl, rfl, rfl, here, here.outputs site⟩

/-- If the reference returns at the given fuel, the C execution with
    deterministic results also returns at that fuel with matching
    parameter bits. -/
theorem Paired.of_return (h : Paired c policy m host Prediction.reference args fuel)
    (ret : Machine.exec p policy fuel (Machine.frame c.proc args) [] m = .ok (.returned ok out, m)) :
    ∃ j store, observe c host args fuel = .returned ok store ∧ Here c j out store ∧
      Typed.Parameters p.records c.proc.decl (c.proc.decl.liveOnExit ok) out := by
  obtain ⟨_, _, j, store, eq, _, ran, here, args⟩ := h.of_stop ret
  cases eq
  exact ⟨j, store, ran, here, args⟩

theorem Paired.of_native (h : Paired c policy m host choose args fuel)
    (ret : observe c host args fuel = .returned ok store) :
    ∃ j out, Here c j out store ∧ Typed.Parameters p.records c.proc.decl (c.proc.decl.liveOnExit ok) out ∧
      Completion p policy oracle (Machine.frame c.proc args) [] m state (.returned ok out) m state ∧
      (Deterministic choose → Machine.exec p policy fuel (Machine.frame c.proc args) [] m = .ok (.returned ok out, m)) := by
  unfold Paired at h
  rw [ret] at h
  cases h with
  | returned bound trace site here =>
    exact ⟨_, _, here, here.outputs site, trace.complete site, fun det => trace.exact det site bound⟩

private theorem Steps.rank (h : Steps c policy choose m n i s j t) (fwd : c.Forward) : i + n ≤ j := by
  induction h with
  | start => exact Nat.le_refl _
  | more listed hit edge _ _ ih =>
    have lt := fwd _ listed _ (by simpa only [hit, Option.map_some, Option.getD_some] using edge)
    omega

/-- When each feasible control edge advances the program counter,
    any input returns within the number of sites in the procedure. -/
theorem Paired.terminates (pair : Paired c policy m host choose args fuel)
    (fwd : c.Forward) (enough : c.proc.code.size ≤ fuel) :
    ∃ ok store, observe c host args fuel = .returned ok store := by
  unfold Paired at pair
  generalize result : observe c host args fuel = status at pair ⊢
  cases pair with
  | running trace here =>
    have rank := trace.rank fwd
    obtain ⟨_, _, hit, _⟩ := (c.body.points _ here.listed).resolve_right (fun plan => plan.1.private_ c.body.signature)
    have bound := (Array.getElem?_eq_some_iff.mp hit).1
    omega
  | returned => exact ⟨_, _, rfl⟩

abbrev FileCertificate (files : Vive.Source.Files) (name : String) := Floating.FileCertificate files name Issued

def certifyFile (files : Vive.Source.Files) (name : String) : Result (FileCertificate files name) :=
  certifyFileWith FloatingC.Flow.inspect files name

end ViveProofs.Renderer.Floating.Flow
