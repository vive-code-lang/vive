-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Worker
import Vive.C.Floating.Primitives

/-!
# Numerical assumptions for a single emitted worker

`requested` proves that each successful evaluation request has the
primitive and precisions read from the calculation. If platforms agree
on the primitives in a definition, every finite prefix has the same
status and physical store on both. This yields an all-input refinement
theorem assuming IEEE results only for those primitives. In particular,
`issued_bits` establishes deterministic reference agreement for any
platform when a definition performs only integer steps on encodings.
-/

namespace ViveProofs.Renderer.Floating

open Vive.Core
open Native.FloatingC (Issued)
open Vive.C.Floating
open Arithmetic.Floating (Completion)

variable {get : Vive.C.Scalar.Lookup}

theorem requested (req : Calculation.request get p c = some call) :
    c.primitive? p = some (call.primitive p) := by
  cases c <;> simp [Calculation.request, bind, Option.bind_eq_some] at req
  case binary =>
    rcases req with ⟨_, op, _, _, _, _, rfl⟩
    simp [Calculation.primitive?, op, Invocation.primitive]
  case fma => rcases req with ⟨_, _, _, _, _, _, rfl⟩; rfl
  all_goals rcases req with ⟨_, _, rfl⟩; rfl

private theorem lookup_member {key : String} (got : List.lookup key rows = some (b : Block)) :
    (key, b) ∈ rows := by
  induction rows with
  | nil => simp at got
  | cons pair rest ih =>
    obtain ⟨label, body⟩ := pair
    by_cases same : key = label
    · subst key; simp [List.lookup] at got; subst body; simp
    · simp [List.lookup, beq_eq_false_iff_ne.mpr same] at got
      exact List.mem_cons_of_mem _ (ih got)

private theorem used (w : Worker) (site : w.fetch label = some (.transfer f))
    (need : f.rhs.primitive? = some op) : op ∈ w.primitives := by
  exact List.mem_filterMap.mpr ⟨_, lookup_member site, need⟩

abbrev Agrees (w : Worker) (a b : Platform) := ∀ p call, call.primitive p ∈ w.primitives → a p call = b p call

private theorem same_formula (h : Agrees w a b) (site : w.fetch label = some (.transfer f)) :
    f.rhs.eval a get = f.rhs.eval b get := by
  cases form : f.rhs with
  | integer => rfl
  | bits p c =>
    rw [Formula.eval, Formula.eval]
    cases req : Calculation.request get p c with
    | none => rfl
    | some call =>
      have reqm := requested req
      have need : f.rhs.primitive? = some (call.primitive p) := by rw [form]; exact reqm
      have eq := h p call (used w site need)
      simp [eq]

theorem same_step (h : Agrees w a b) : w.step a addr s = w.step b addr s := by
  unfold Worker.step
  cases site : w.fetch s.label with
  | none => rfl
  | some block =>
    cases block with
    | ret | control | call | compound => rfl
    | transfer f =>
      have eq : f.exec a addr s.store = f.exec b addr s.store := by
        simp only [Fragment.exec, same_formula h site]
      simp [eq]

theorem same_run (h : Agrees w a b) (fuel : Nat) : w.run a addr fuel s = w.run b addr fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Worker.run, Worker.run, same_step h]
    cases w.step b addr s <;> first | rfl | exact ih

theorem same_returns {cert : Issued p l name} (h : Agrees cert.image.definition.worker a b)
    (ran : Returns cert a args ok out) : Returns cert b args ok out := by
  obtain ⟨store, objects, exec⟩ := ran
  refine ⟨store, objects, fun extra => ?_⟩
  specialize exec extra
  simp only [runWorker, cert.image.definition.parsed] at exec ⊢
  rw [← same_run h]
  exact exec

def Requires (w : Worker) (host : Platform) :=
  ∀ p call, call.primitive p ∈ w.primitives → (meaning p call).permitted p (host p call)

private noncomputable def extendPlatform (w : Worker) (host : Platform) : Platform := by
  classical
  exact fun p call => if call.primitive p ∈ w.primitives then host p call else canonical p call

private theorem extended (h : Requires w host) : IEEEPlatform (extendPlatform w host) := by
  intro p call
  unfold extendPlatform
  split
  · exact h p call ‹_›
  · exact reference_platform p call

private theorem uses_host (w : Worker) (host : Platform) : Agrees w (extendPlatform w host) host := by
  intro p call used
  simp [extendPlatform, used]

theorem Requires.witness (h : Requires w host) :
    ∃ other, Contract other Arithmetic.Floating.Prediction.permitted ∧ Agrees w other host :=
  ⟨extendPlatform w host, (extended h).contract, uses_host w host⟩

theorem Agrees.of_empty (raw : Worker.primitives w = []) (a b : Platform) : Agrees w a b := by
  intro p call used
  simp [raw] at used

private theorem single_result (p : Vive.IEEE.Precision) (call : Invocation p) {out : Vive.IEEE.Raw p}
    (one : (call.primitive p).singleResult) (h : (meaning p call).permitted p out) :
    canonical p call = out := by
  cases call <;> try contradiction
  exact (Arithmetic.Floating.pack_iff Nat.zero_lt_one).mpr h

theorem Agrees.unique (one : Worker.singleResult w) (required : Requires w host) : Agrees w canonical host := by
  intro p call used
  exact single_result p call (List.all_eq_true.mp one _ used) (required p call used)

/-- The numerical target assumptions involve only operations occurring
    in the body of the selected C worker, with their exact precisions. -/
theorem issued_required (cert : Issued p l name) (h : Requires cert.image.definition.worker host)
    (inputs : Arguments cert args) :
    ∃ ok out, Returns cert host args ok out ∧
      Completion p policy oracle (Reference.Machine.frame cert.image.proc args) [] mem state (.returned ok out) mem state := by
  obtain ⟨ok, out, ran, source⟩ := issued_refinement cert (extended h) inputs
  exact ⟨ok, out, same_returns (uses_host _ _) ran, source⟩

/-- A worker with an empty primitive list is independent of the
    numerical platform and implements the deterministic Core machine. -/
theorem issued_bits (cert : Issued p l name) (raw : Worker.primitives cert.image.definition.worker = [])
    (host : Platform) (inputs : Arguments cert args) :
    ∃ ok out, Returns cert host args ok out ∧
      ∀ extra, Reference.Machine.exec p policy (extra + cert.image.source.actions.length + 1)
        (Reference.Machine.frame cert.image.proc args) [] mem = .ok (.returned ok out, mem) := by
  obtain ⟨ok, out, ran, source⟩ := issued_canonical cert inputs
  exact ⟨ok, out, same_returns (.of_empty raw _ _) ran, source⟩

theorem required_status (cert : Issued p l name) (conforms : Requires cert.image.definition.worker platform) (inputs : Arguments cert args)
    (fuel : Nat) :
    let d := cert.image.definition
    let w := d.worker
    match runWorker d.text platform w.address fuel (initial w args) with
    | .undefined => False
    | .running _ => True
    | .returned ok store => ∃ out, Objects w w.address store out ∧
        Completion p policy oracle (Reference.Machine.frame cert.image.proc args) [] mem state (.returned ok out) mem state := by
  have status := issued_status (policy := policy) (oracle := oracle) (mem := mem) (state := state)
    cert (extended conforms) inputs fuel
  simp only [runWorker, cert.image.definition.parsed] at status ⊢
  rw [same_run (uses_host _ _)] at status
  exact status

theorem bits_require_nothing (raw : Worker.primitives w = []) (host : Platform) : Requires w host := by
  intro p call used
  simp [raw] at used

end ViveProofs.Renderer.Floating
