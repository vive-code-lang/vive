-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Infinite
import Vive.Core.Reference.Provider.Call

/-!
VC-002, VC-015. Divergence of the serial Reference machine means that
one execution takes infinitely many instructions. A blocked provider has
no next step. A loop of unconditional jumps takes a step on each jump.
The relation quantifies over a single consistent sequence of provider
responses, even when several responses are possible at a call.
-/

namespace ViveProofs.Divergence
open Vive.Core Reference Reference.Machine

/-- The live machine immediately before a serial instruction. -/
structure Configuration (σ : Type) where
  frame : Machine.Frame
  stack : List Continuation
  memory : Memory
  host : σ

def Continues (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (s t : Configuration σ) : Prop :=
  Provider.Step p policy oracle s.frame s.stack s.memory s.host
    (.next t.frame t.stack t.memory) t.host

/-- Existence of an infinite sequence of successful transitions from this
    configuration. For a nondeterministic provider this is may-divergence. -/
def Diverges (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (start : Configuration σ) : Prop :=
  Vive.Analysis.Infinite (Continues p policy oracle) start

theorem Diverges.tail (d : Diverges p policy oracle s) :
    ∃ t, Continues p policy oracle s t ∧ Diverges p policy oracle t :=
  Vive.Analysis.Infinite.tail d

/-- To exhibit a stream, maintain a set of configurations that can always
    take one concrete step back into that set. -/
theorem Diverges.coinduct {live : Configuration σ → Prop} (initial : live s)
    (more : ∀ t, live t → ∃ u, Continues p policy oracle t u ∧ live u) :
    Diverges p policy oracle s :=
  Vive.Analysis.Infinite.coinduct initial more

/-- Some finite path ends in a live frame with no permissible step.
    Ordinary refusal and fault both have a transition. -/
inductive CanBlock (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Machine.Frame → List Continuation → Memory → σ → Prop where
  | stop (blocked : ∀ n h, ¬ Provider.Step p policy oracle f ks m state n h) :
      CanBlock p policy oracle f ks m state
  | next (first : Provider.Step p policy oracle f ks m state (.next g ls mem) host)
      (rest : CanBlock p policy oracle g ls mem host) : CanBlock p policy oracle f ks m state

end ViveProofs.Divergence
