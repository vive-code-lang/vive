-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Expansion
import ViveProofs.Diagnostics.Signatures.Providers
import ViveProofs.Diagnostics.Signatures.Slices
import ViveProofs.Diagnostics.Signatures.Scope
import Vive.Core.Check.Origin
import Vive.Core.Check.Visibility

/-! Locate every header and instruction in the linked declaration inventory. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open Admission

def imports (deps : Imports) := deps.members.map (·.signature) ++ deps.slices.map (·.source)

private theorem issued_workers (ok : lowerSlices mode p hs deps memo = .ok (out,added,authored,rs)) :
    Inventory p.procs (hs ++ deps.slices.map (·.source)) out.procs := by
  cases mode
  · exact sliced ok
  cases Except.ok.inj ok
  exact Inventory.refl _

theorem inventory (ok : bindBodies p concrete deps memo = .ok out) : Inventory p.procs (imports deps) out.locals := by
  obtain ⟨trace⟩ := scope_trace ok
  have before := (((expansion trace.expand).trans (forwarded trace.providers)).trans
    (issued_workers trace.split)).trans (installed trace.bind)
  intro dst mem
  obtain ⟨src,hit,run⟩ := Result.mapM_produced trace.bodies mem
  rw [(publication run).decl]
  exact (before src hit).after (.same ⟨rfl,rfl,rfl⟩ rfl)

theorem bound (ok : bindBodies p concrete deps memo = .ok out) : Links p.procs out.locals := (inventory ok).links

theorem supplied {o : Admission.Origin} (accepted : o.Produces p concrete excluded graph) :
    Inventory p.procs [] o.source.procs := by
  obtain ⟨b,run,src,_⟩ := accepted.bound
  have eq := (bound_records run).2.1
  rw [←src,eq]
  simpa [imports] using inventory run

theorem sources {o : Admission.Origin} (accepted : o.Produces p concrete excluded graph) :
    Links p.procs o.source.procs := (supplied accepted).links

end ViveProofs.Diagnostics.Signatures
