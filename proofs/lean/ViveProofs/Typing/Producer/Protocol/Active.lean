-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Specialization
import ViveProofs.Typing.Producer.Protocol.Visits
import ViveProofs.Typing.Producer.Protocol.Callback.Rebuild

/-! Grant tables for the least fault policy on the producer’s active instructions. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open Vive.Core.Typing (Notes)
open Requirements (Visits)
open KeyLower

/-- The least fault policy of the active frame table supplies a grant
    assignment for every procedure of the returned program. -/
def Active (p : Checked) (n : Notes) := ∃ fs, Typing.Faults.collect p n = .ok fs ∧ Granted p fs

theorem Active.granted (ok : Active p n) (chosen : Typing.Faults.collect p n = .ok fs) : Granted p fs := by
  obtain ⟨_,read_,has⟩ := ok
  rwa [Except.ok.inj (read_.symm.trans chosen)] at has

theorem Active.least (ok : Active p n) :
    ∃ fs, Typing.Faults.collect p n = .ok fs ∧ Typing.Faults.Policy p n fs ∧
      (∀ policy, Typing.Faults.Policy p n policy → ∀ k ∈ fs, k ∈ policy) ∧ Granted p fs := by
  obtain ⟨s,run,grant⟩ := ok
  obtain ⟨h,least_⟩ := Typing.Faults.collected run
  exact ⟨s,run,h,least_,grant⟩

theorem Receipt.collect (r : Receipt p) (meta : Callback.Recorded p) (seen : Visits p n) : Active p n := by
  obtain ⟨s,run⟩ := Typing.Faults.terminates p n
  exact ⟨s,run,r.active run seen meta.providers.calls (meta.visible n)⟩

theorem rawActive (cb : Callback.Declared raw.procs) (ok : Vive.Core.check raw = .ok p)
    (sel : p.specializeRoots roots = .ok (g,labels)) (vis : Visits g n) : Active g n :=
  (source ok sel).collect ((Callback.checked ok cb).selected sel) vis

theorem imageActive (meta : Callback.Recorded p) (build_ : ConcreteImage.build p root all reqs = .ok image)
    (accept : image.recheck = .ok out) (vis : Visits out n) : Active out n :=
  (imageGrants build_ accept).collect (Callback.rechecked meta build_ accept) vis

theorem filesActive (ok : Vive.Compiler.fromFiles texts = .ok p)
    (sel : p.specializeRoots roots = .ok (g,labels)) (vis : Visits g n) : Active g n := by
  obtain ⟨_,_,run⟩ := Result.bind_ok ok
  obtain ⟨_,decl,run⟩ := Result.bind_ok run
  exact rawActive (Callback.modules decl) run sel vis

theorem fromFilesActive (ok : Vive.Compiler.fromFiles texts = .ok p)
    (sel : p.prepareRoots root = .ok (g,labels)) (vis : Visits g n) : Active g n := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact filesActive ok ((Surface.RootSelection.singleton_iff p root).mpr sel) vis

theorem fromSourceActive (ok : Vive.Compiler.fromSource text = .ok p)
    (sel : p.specializeRoots roots = .ok (g,labels)) (vis : Visits g n) : Active g n := by
  obtain ⟨_,_,run⟩ := Result.bind_ok ok
  obtain ⟨_,decl,run⟩ := Result.bind_ok run
  exact rawActive (Callback.modules decl) run sel vis

theorem filesContexts (ok : Vive.Compiler.fromFiles texts = .ok p)
    (sel : p.specializeRoots roots = .ok (g,labels)) (ctx : Typing.Contexts g plan g.procs n.frames) : Active g n :=
  filesActive ok sel (visits ctx (Packages.WorkerLookup.specialized sel))

theorem preparedContexts (ok : Vive.Compiler.fromFiles texts = .ok p)
    (sel : p.prepareRoots root = .ok (g,labels)) (ctx : Typing.Contexts g plan g.procs n.frames) : Active g n := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact filesContexts ok ((Surface.RootSelection.singleton_iff p root).mpr sel) ctx

end ViveProofs.Typing.Producer.Protocol
