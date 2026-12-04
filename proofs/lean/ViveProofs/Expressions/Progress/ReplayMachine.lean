-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Replay

/-! A Reference execution becomes deterministic after recording the
    concrete effect and resulting host state of each native call.
    Projecting those states recovers the original execution. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open ViveProofs.Divergence (Diverges Configuration Continues)

namespace Physical
variable {oracle : Provider.Oracle σ}

private theorem step (h : Provider.Step p policy oracle f ks m a next b) :
    ∃ choice, ∀ (plan : Responses σ) n, Allowed plan n choice →
      Provider.Step p policy (resolve oracle plan) f ks m (a,n) next (b,bump n choice) := by
  cases h with
  | ordinary go => exact ⟨none,fun _ _ _ => .ordinary go⟩
  | foreign called =>
    cases called with
    | dispatch site prep found leaf response =>
      exact ⟨some (_,b),fun _ _ admit => .foreign (.dispatch site prep found leaf (resolve.recorded response (admit rfl)))⟩

private theorem forget (h : Provider.Step p policy (resolve oracle plan) f ks m a next b) :
    Provider.Step p policy oracle f ks m a.1 next b.1 := by
  cases h with
  | ordinary go => exact .ordinary go
  | foreign called =>
    cases called with
    | dispatch site prep found leaf response =>
      exact .foreign (.dispatch site prep found leaf (resolve.forget response))

private def lift (s : Configuration σ) (turn : Nat) : Configuration (σ × Nat) :=
  ⟨s.frame,s.stack,s.memory,s.host,turn⟩

private def drop (s : Configuration (σ × Nat)) : Configuration σ :=
  ⟨s.frame,s.stack,s.memory,s.host.1⟩

theorem recorded {root : Configuration σ} :
    Diverges p policy oracle root ↔ ∃ plan, Diverges p policy (resolve oracle plan) (lift root 0) := by
  let replay := fun plan => Continues p policy (resolve oracle plan)
  constructor
  · intro h
    exact record (original := Continues p policy oracle) (play := replay) (encode := lift) (fun {x y} move => step (oracle := oracle) move) h
  · rintro ⟨plan,h⟩
    exact project (original := Continues p policy oracle) (replay := replay plan) (drop := drop)
      (fun {x y} t => forget (oracle := oracle) t) h

end Physical

end ViveProofs.Expressions.Progress
