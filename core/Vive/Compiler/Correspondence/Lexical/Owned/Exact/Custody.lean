-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody.Fault

/-!
# Per-invocation resource accounting at a supplied fault

The lexical states identify the assets of every suspended caller.
For each caller, `reserves` gives the exact count at each owner
ID and host handle and the exact amount of capacity. Actual
receipts are grouped in pending-call order, innermost first.

`receipts_iff` matches source and physical inventories at every
identity of each caller. `Custody.exact_iff` also identifies
their complete order within each frame when there is at most
one distinct owner ID and one distinct host handle per caller.
`Custody.actual_iff` relates issued receipts to the serial fault,
its message and the complete final memory and host state.

The accounting law needs initial funding for the input resources,
a program using ordinary frame storage, and conservation by
supplied native replies. The closed oracle meets the latter
condition.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

open FrameOccupancy.Composition (Inputs)
open Custody (Funding Prescribed Issued amounts)
variable {g : Checked} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

theorem Family.receipts_iff (family : Family p g) (ctx : Session g σ) (own : (p.definition ctx.root).isSome)
    (credit : Funding ctx) :
    Prescribed p ctx events origin msg receipts ↔
      ∃ actual, Issued p ctx events origin msg actual ∧ actual.map amounts = receipts.map amounts := by
  constructor
  · intro src; exact src.issue credit family own
  · rintro ⟨actual,done,same⟩
    obtain ⟨cut,why,eq⟩ := done.prescribed credit
    exact ⟨cut,why,same.symm.trans eq⟩

theorem Certificate.receipts_iff (cert : Certificate catalog g named root)
    (inputs : Inputs g.records cert.worker.decl args) (paid : Typed.Accounting.Pays g oracle)
    (frames : Typed.Accounting.NoPools g root cert.original.notes)
    (funds : Reference.Ownership.Asset.capacity.frame args ≤ m.held) :
    let ctx := cert.session policy inputs paid.supplied m h
    Prescribed cert.source ctx events origin msg receipts ↔
      ∃ actual, Issued cert.source ctx events origin msg actual ∧ actual.map amounts = receipts.map amounts :=
  cert.family.receipts_iff _ cert.included ⟨frames,paid,funds⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
