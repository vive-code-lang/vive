-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Maps
import ViveProofs.Expressions.History.Physical

/-! An infinite Reference execution selects a deterministic sequence
    of provider replies. Projecting the replay recovers divergence
    under the original provider. -/
namespace ViveProofs.Expressions.Progress.Physical
open Vive.Core Reference
open ViveProofs.Divergence (Configuration Diverges)
variable {oracle : Provider.Oracle σ}

private def lift (s : Configuration σ) (turn : Nat) : Configuration (σ × Nat) :=
  ⟨s.frame,s.stack,s.memory,s.host,turn⟩

theorem recorded {root : Configuration σ} :
    Diverges p policy oracle root ↔ ∃ plan, Diverges p policy (resolve oracle plan) (lift root 0) :=
  History.Physical.diverges.symm.trans ((History.Physical.process p policy).replies_only.trans
    (exists_congr fun _ => History.Physical.diverges (v := lift root 0)))

end ViveProofs.Expressions.Progress.Physical
