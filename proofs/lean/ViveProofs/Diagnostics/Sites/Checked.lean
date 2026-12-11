-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import ViveProofs.Diagnostics.Sites.Terminal

/-! VC-018. Public admission and generic rechecking supply the
    per-instruction provenance of the final allocated frame. -/
namespace ViveProofs.Diagnostics.Sites
open Vive.Core

theorem checked {pc : Nat} (ran : check p = .ok g) (member : q ∈ g.procs) (hit : q.code[pc]? = some ins) :
    ∃ o : Admission.Origin, o.Produces p false {} g ∧ Allocated o q pc ins := by
  obtain ⟨o,accepted⟩ := check_bodies ran
  exact ⟨o,accepted,issued accepted member hit⟩

theorem rechecked {pc : Nat} {image : KeyLower.ConcreteImage}
    (ran : image.recheck = .ok g) (member : q ∈ g.procs) (hit : q.code[pc]? = some ins) :
    ∃ o : Admission.Origin, o.Produces image.program true image.excludedFaults g ∧ Allocated o q pc ins := by
  obtain ⟨o,accepted⟩ := image.recheck_bodies ran
  exact ⟨o,accepted,issued accepted member hit⟩

/-- Recover the original module read and configuration, and the
    complete route from resolution through SSA for an allocated PC. -/
theorem fromFiles {pc : Nat} (ran : Vive.Compiler.fromFiles files configure = .ok g)
    (member : q ∈ g.procs) (hit : q.code[pc]? = some ins) :
    ∃ modules decls input, files.modules = .ok modules ∧ Vive.Frontend.declarations modules = .ok decls ∧
      configure decls.program = .ok input ∧ check input = .ok g ∧
        ∃ o : Admission.Origin, o.Produces input false {} g ∧ Allocated o q pc ins := by
  obtain ⟨modules,read,ran⟩ := Result.bind_ok ran
  obtain ⟨decls,linked,ran⟩ := Result.bind_ok ran
  obtain ⟨input,bound,ran⟩ := Result.bind_ok ran
  exact ⟨modules,decls,input,read,linked,bound,ran,checked ran member hit⟩

end ViveProofs.Diagnostics.Sites
