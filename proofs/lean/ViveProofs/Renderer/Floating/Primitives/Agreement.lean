-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Primitives
import ViveProofs.Renderer.Floating.Platform

/-! A parsed worker uses only the numerical primitives it names. Two
    platforms that agree on these primitives produce the same status
    and store at every fuel. -/

namespace ViveProofs.Renderer.Floating
open Vive.C.Floating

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

def Requires (w : Worker) (host : Platform) :=
  ∀ p call, call.primitive p ∈ w.primitives → (meaning p call).permitted p (host p call)

/-- Complete the platform with the canonical implementation outside
    the selected worker's primitive set. -/
theorem Requires.extension (h : Requires w host) :
    ∃ other, IEEEPlatform other ∧ Agrees w other host := by
  classical
  let other : Platform := fun p call =>
    if call.primitive p ∈ w.primitives then host p call else canonical p call
  refine ⟨other, ?_, ?_⟩
  · intro p call
    unfold other
    split
    · exact h p call ‹_›
    · exact reference_platform p call
  · intro p call used
    simp [other, used]

theorem Requires.witness (h : Requires w host) :
    ∃ other, Contract other Arithmetic.Floating.Prediction.permitted ∧ Agrees w other host := by
  obtain ⟨other, valid, same⟩ := h.extension
  exact ⟨other, valid.contract, same⟩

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

theorem bits_require_nothing (raw : Worker.primitives w = []) (host : Platform) : Requires w host := by
  intro p call used
  simp [raw] at used

end ViveProofs.Renderer.Floating
