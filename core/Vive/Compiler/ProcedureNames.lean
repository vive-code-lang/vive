-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Check.ProcedureNames
import Vive.Core.Check.MethodNames
import Vive.Core.Check.Visibility

/-! Name uniqueness on the entry points that admit source declarations. -/
namespace Vive.Compiler
open Core.Result

structure CallableNames (p : Core.Checked) : Prop where
  procedures : (p.procs.map (·.decl.name)).Nodup
  methods : p.methods.Unique

theorem check_names (h : check modules configure = .ok p) : CallableNames p := by
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  exact ⟨Core.check_unique h,Core.check_methodNames h⟩

theorem fromFiles_names (h : fromFiles files configure = .ok p) : CallableNames p := by
  obtain ⟨_,_,h⟩ := bind_ok h
  exact check_names h

theorem fromSource_names (h : fromSource text = .ok p) : CallableNames p := by
  obtain ⟨_,_,h⟩ := bind_ok h
  exact check_names h

theorem check_unique (h : check modules configure = .ok p) : (p.procs.map (·.decl.name)).Nodup :=
  (check_names h).procedures

theorem fromFiles_unique (h : fromFiles files configure = .ok p) : (p.procs.map (·.decl.name)).Nodup :=
  (fromFiles_names h).procedures

theorem fromSource_unique (h : fromSource text = .ok p) : (p.procs.map (·.decl.name)).Nodup :=
  (fromSource_names h).procedures

end Vive.Compiler
