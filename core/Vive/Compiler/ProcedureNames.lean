-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import Vive.Core.Check.ProcedureNames

/-! Name uniqueness on the entry points that admit source declarations. -/
namespace Vive.Compiler
open Core.Result

theorem check_unique (h : check modules configure = .ok p) : (p.procs.map (·.decl.name)).Nodup := by
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  exact Core.check_unique h

theorem fromFiles_unique (h : fromFiles files configure = .ok p) : (p.procs.map (·.decl.name)).Nodup := by
  obtain ⟨_,_,h⟩ := bind_ok h
  exact check_unique h

theorem fromSource_unique (h : fromSource text = .ok p) : (p.procs.map (·.decl.name)).Nodup := by
  obtain ⟨_,_,h⟩ := bind_ok h
  exact check_unique h

theorem Coverage.ProviderSource.bind_unique (s : Coverage.ProviderSource) (h : s.bind graph = .ok input) :
    (input.program.procs.map (·.decl.name)).Nodup := by
  unfold Coverage.ProviderSource.bind at h
  split at h
  · simp only [pure_bind] at h
    obtain ⟨_,_,h⟩ := bind_ok h
    split at h
    all_goals
      obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨_,checked,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      cases Except.ok.inj h
      exact check_unique checked
  · contradiction

end Vive.Compiler

