-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Interactions.Family
import ViveProofs.Expressions.Resources.Roles

/-! The interpretation uses the retained resource declarations and
    the supplier reconstructed from their text. Rekeying the
    deployed graph preserves every divergent history. Replaying
    an opaque helper starts at the caller's current receipt index. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Interactions
open Reference Lexical.Owned.Exact
open ViveProofs.Expressions.History (Journal Span Tracked CompleteAt replay cut)
open ViveProofs.Ownership.Divergence (Busy Possible)

open FrameOccupancy.Composition (Inputs)
variable {o : Provider.Oracle σ} {t : Journal σ}

private theorem both (same : Coupled x y) : Pending x policy o t = Pending y policy o t := by
  funext n args m h
  apply propext
  rw [pending,pending]
  exact CompleteAt.transfer fun u => by rw [same.busy policy (replay o u)]

theorem coupled (pair : Coupled x y) : Follows p x policy o t root_ ↔ Follows p y policy o t root_ := by
  unfold Follows tick move supply
  rw [pair.agrees _ policy (replay o t),both pair]

def meaning (m : Meaning) (policy : RunPolicy) (o : Provider.Oracle σ) (t : Journal σ)
    (name : String) (args : Slots) (mem : Memory) (h : σ) :=
  Follows m.program m.suppliers policy o t (.start name args mem (h,0))

theorem verified (c : Verified src g name target) (input : Inputs g.records c.worker.decl args)
    (supplied : Provider.Supplies g o (Typed.Reply g.records)) :
    meaning src policy o t name args m h ↔ History.Physical.history g policy o ⟨Machine.frame c.worker args,[],m,h⟩ t := by
  let ctx := c.session policy input supplied m h
  calc
    _ ↔ Follows src.program c.labels.workers policy o t (.start name args m (h,0)) := coupled c.coupled
    _ ↔ History.Physical.history c.labels.workers policy o ⟨Machine.frame c.lexical args,[],m,h⟩ t :=
      family c.family ctx (src.program.value c.included)
    _ ↔ _ := by
      rw [History.Physical.precise,History.Physical.precise]
      exact History.Minimal.transfer (fun _ => ViveProofs.Divergence.linked_iff c.link c.entry c.deployed)

end Interactions

end ViveProofs.Expressions.Resources
