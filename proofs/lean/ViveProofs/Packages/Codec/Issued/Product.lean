-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Rows
import ViveProofs.Packages.Codec.Selection.Package
import ViveProofs.Packages.Publication

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open Vive.Compiler.Package (admit refineMember invokeReference refresh)
open Select
private theorem printed_signature (d : Proc) : Printed (Publication.mark visible (Publication.header d)) := by
  unfold Printed Publication.mark; split <;> rfl

private theorem description {q : CheckedProc} (form : HeaderForm q.decl)
    (done : Publication.Describes srcGraph checkedGraph deps private_ src q quiet needs m) : Content m := by
  refine ⟨?_,?_⟩
  · rw [done.signature]; exact printed_signature _
  · rw [done.body]
    intro b hit; cases hit
    unfold Publication.markBody Publication.mark
    split <;> exact form

/-- Publication describes the local rows from this check. Body reuse
    can supply earlier frame data, but the declaration comes from the
    current resolution. Refinement in the command preserves it. -/
theorem admitted (noRewrite : Preserves f)
    (ran : admit identity modules deps old origins hidden f edits symbols = .ok product) :
    Offered product.image := by
  obtain ⟨_,_,_,_,_,_,_,raw,_,_,ok,sent⟩ := Publication.admitted ran
  intro m mem
  obtain ⟨row,inside,published⟩ := sent.fromSource m mem
  exact description (checked (authored raw) noRewrite ok inside).read published

theorem published (ran : admit identity modules deps old origins hidden (refineMember visible rules) edits symbols = .ok product) :
    Offered product.image := admitted ordinary ran

theorem simple (ran : admit identity modules deps old origins hidden = .ok product) :
    Offered product.image := admitted (by intro _ _ _ h; cases h; rfl) ran

theorem refreshed (given : Supplies (u::deps)) (ran : refresh u deps = .ok replacement) : Offered replacement := by
  obtain ⟨p,_,rep⟩ := Publication.refreshed ran
  intro m hit
  obtain ⟨_,_,q,found,reported⟩ := rep.inputs m hit
  exact description (offered_link given rep.linked _ _ (Instances.procedure_iff.mpr found)) reported

theorem sources (prior : Supplies deps)
    (run : admit identity modules deps old origins hidden (refineMember visible rules) edits symbols = .ok product) :
    Supplies (product.image :: deps) := List.forall_mem_cons.mpr ⟨published run,prior⟩

/-- The exact compiler path starts with decoded dependencies and uses
    the source refinement function before publishing the local image. -/
theorem selection (files : Serialized deps)
    (run : admit identity modules deps old origins hidden (refineMember visible rules) edits symbols = .ok product)
    (roots : List String) :
    (reopen (product.image :: deps) >>= fun units => Select.plan units roots) =
      (Select.plan (product.image :: deps) roots).map selected :=
  Select.roots (sources (Select.inputs files) run) roots

theorem reference (files : Serialized deps)
    (run : admit identity modules deps old origins hidden (refineMember visible rules) edits symbols = .ok product) (root : String) :
    (reopen (product.image :: deps) >>= fun units => invokeReference units root ins ranges fuel bytes) =
      invokeReference (product.image :: deps) root ins ranges fuel bytes :=
  reference_call (sources (Select.inputs files) run) root

end ViveProofs.Packages.Codec.Issued
