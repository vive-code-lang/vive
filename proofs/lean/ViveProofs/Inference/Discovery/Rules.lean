-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Domains
import ViveProofs.Inference.Discovery.Lanes
import ViveProofs.Inference.Discovery.Operators
import ViveProofs.Inference.Discovery.Schemes

/-! Each expression in the static discovery profile contributes its
    lexical equations on a compatible assignment. An expected type
    is one additional equation on the expression result. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

theorem value_launch : Value hs Γ (.propagate mark (.spawn group #[.ret site (some (.call n args))])) ty ↔
    Value hs Γ (.call n args) ty :=
  ⟨fun h => by cases h; assumption, .launch⟩

theorem value_await : Value hs Γ (.awaitTask mark (.name t)) ty ↔ Value hs Γ (.name t) ty :=
  ⟨fun h => by cases h; assumption, .await⟩

theorem generates_launch (worker : Generates lang keys (.call n args)) :
    Generates lang keys (.propagate mark (.spawn group #[.ret site (some (.call n args))])) := by
  intro old q ins expected slot defer
  rw [probe.eq_9]
  exact (worker q ins expected slot false).congr (by simp [wanted, value_launch])

theorem generates_await (observation : Generates lang keys (.name t)) :
    Generates lang keys (.awaitTask mark (.name t)) := by
  intro old q ins expected slot defer
  rw [probe.eq_10]
  exact (observation q ins expected slot false).congr (by simp [wanted, value_await])

theorem generates (e : Static lang keys expr) : Generates lang keys expr := by
  induction e with
  | name key => exact generates_name key
  | number => exact generates_number
  | boolean => exact generates_boolean
  | lanes single head count _ ih =>
    obtain ⟨_, op, arity⟩ := count
    exact Handles.generates (handles_lanes head op arity ih) single head
  | procedure single head arity _ ih => exact generates_procedure single head arity ih
  | launch _ ih => exact generates_launch ih
  | await _ ih => exact generates_await ih
  | unary _ ih => exact generates_unary ih
  | binary _ _ left right => exact generates_binary left right
  | template single head arity _ ih => exact Handles.generates (handles_template head arity ih) single head
  | record single head arity _ ih => exact Handles.generates (handles_record head arity ih) single head
  | conversion single head _ ih => exact Handles.generates (handles_conversion head ih) single head

end ViveProofs.Inference.Discovery
