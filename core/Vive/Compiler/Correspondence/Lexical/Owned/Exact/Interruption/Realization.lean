-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption.Travel

/-!
# Physical realization of interrupted lexical calls

An invalid primitive request and an unanswered native call have
no serial transition. An interrupted local worker supplies its
own outcome at its original entry state. Each earlier retained
caller contributes its exact suspended values to the unwind.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption

open Core Reference Marked
open Paths (Location Focus Event Walk Active Move)
open Provider (Incident Blocked Interrupted Interrupts)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

private def visible : Op → Bool
  | .exchange .. | .host .. => true
  | _ => false

private theorem badPrimitive {a : Location σ} (site : a.proc.code[a.pc]? = some (.step op y z)) (vis : visible op)
    (invalid : ∀ e, runOp ctx.policy a.slots a.mem op ≠ .ok e) : Blocked g ctx.policy ctx.oracle a.frame [] a.mem a.host := by
  intro n k step
  change Provider.Step g ctx.policy ctx.oracle ⟨a.proc,a.pc,a.slots⟩ [] a.mem a.host n k at step
  cases step with
  | ordinary raw =>
    cases ran : runOp ctx.policy a.slots a.mem op with
    | ok e => exact invalid e ran
    | error err =>
      unfold visible at vis
      split at vis <;> first | contradiction | simp [Machine.advance,site,ran,bind,Except.bind] at raw
  | foreign call =>
    cases call with
    | dispatch fetch _ _ _ _ =>
      cases Option.some.inj (site.symm.trans fetch)
      contradiction

theorem badItem {a : Location σ} (site : a.proc.code[a.pc]? = some (.step (.exchange x (.lit i) y) yes no)) (diff : x ≠ y)
    (invalid : Exchange.replace i a.slots[x]! a.slots[y]! = none) : Blocked g ctx.policy ctx.oracle a.frame [] a.mem a.host := by
  apply badPrimitive site rfl
  intro e ran
  obtain ⟨v,_⟩ := Exchange.replace_of_run diff ran
  rw [invalid] at v
  contradiction

theorem badText {a : Location σ} (site : a.proc.code[a.pc]? = some (.step (.host (.textEq x y)) yes no))
    (invalid : equalText a.mem a.slots[x]! a.slots[y]! = none) : Blocked g ctx.policy ctx.oracle a.frame [] a.mem a.host := by
  apply badPrimitive site rfl
  intro e ran
  obtain ⟨v,_⟩ := comparedText ran
  rw [invalid] at v
  contradiction

def Origin.final (o : Origin σ) (ks : Stack) := o.cause.settle ks o.mem

theorem At.ended (at_ : At p ctx a origin ks) : Ended ctx a origin.cause (origin.final ks) origin.host := by
  cases at_ with
  | worker fetch prep found local_ _ run => exact Interruption.worker fetch prep found local_ run
  | native fetch prep found leaf _ absent => exact ⟨0,.blocked ((Blocked.native_iff fetch prep found leaf).mpr absent)⟩
  | item fetch diff bad => exact ⟨0,.blocked (badItem fetch diff bad)⟩
  | text fetch bad => exact ⟨0,.blocked (badText fetch bad)⟩

theorem Explained.ended (proof : Explained p ctx a events origin ks) : Ended ctx a origin.cause (origin.final ks) origin.host := by
  induction proof with
  | here issue => exact issue.ended
  | quiet path _ ih => exact prepend path ih
  | go act _ _ ih => simpa only [Origin.final,Incident.settle_append] using through act ih

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
