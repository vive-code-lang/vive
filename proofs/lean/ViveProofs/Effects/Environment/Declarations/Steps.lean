-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Environment.Declarations.Values

/-! Successful declaration passes project to an operation on
    value tables. Late body checking may fill function slots. -/
namespace ViveProofs.Effects.Environment.Declarations
open Vive.Surface
open Vive.Core.Result (bind_ok)

def step (f : α → β → α) (q : α) (x : Option β) := (x.map (f q)).getD q

theorem announces (env : TypeEnv) (d : Decl) :
    erase (Elaboration.Environment.declare env d) = step declare (erase env) (value d) := by
  unfold Elaboration.Environment.declare value
  cases d.value <;> rfl

theorem registers (ok : Elaboration.Environment.register path e d = .ok out) :
    erase out = step install (erase e) (value d) := by
  unfold Elaboration.Environment.register at ok
  unfold value
  cases val : d.value <;> simp only [val] at ok <;> try (cases ok; rfl)
  case record fs =>
    cases Except.ok.inj ok
    simp [step,install,Array.map_map,Function.comp_def,written]
    rfl
  case sum vs =>
    cases Except.ok.inj ok
    simp [step,install,Array.map_map,Function.comp_def,written]
    rfl
  case function fn =>
    repeat' first | (cases Except.ok.inj ok; rfl) | contradiction | obtain ⟨_,_,ok⟩ := bind_ok ok | split at ok

end ViveProofs.Effects.Environment.Declarations
