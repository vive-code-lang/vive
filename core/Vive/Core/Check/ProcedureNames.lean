-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SourceScope.Names
import Vive.Core.Check.CallableOrder
import Vive.Core.Check.Visibility

/-! Body publication preserves the names assigned by the lexical scope. -/
namespace Vive.Core.Admission
open Result

/-- The compiler's actual source and imported headers have distinct internal
    names when they enter body checking, in both positional and stable mode. -/
theorem bound_unique (done : bindBodies p recheck imports memo = .ok bound) :
    (bound.source.procs.map Proc.name).Nodup := by
  obtain ⟨t⟩ := scope_trace done
  obtain ⟨order,facts⟩ := ProcedureScope.imports_wellNamed (ProcedureScope.bind_wellNamed t.bind) t.attach
  have names : bound.locals.map Proc.name = t.localScope.procs.map Proc.name := by
    apply map_projection (make:=id) (f:=bindBody bound.scope)
    · simpa using t.bodies
    intro d q run
    rw [(publication run).decl]
    rfl
  rw [t.complete,List.map_append,names,← List.map_append,← order]
  exact facts.unique

theorem prepared_unique (done : prepareBindings p concrete {} none excluded = .ok unit) :
    (unit.checked.procs.map (·.decl.name)).Nodup := by
  rw [prepared_names done]
  obtain ⟨bound,ready,done⟩ := bind_ok done
  obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok done
  cases Except.ok.inj done
  exact bound_unique ready

end Vive.Core.Admission

namespace Vive.Core

theorem check_unique (h : check p = .ok q) : (q.procs.map (·.decl.name)).Nodup := by
  obtain ⟨_,accepted,rfl⟩ := check_prepared h
  exact Admission.prepared_unique accepted

theorem KeyLower.ConcreteImage.recheck_unique (img : KeyLower.ConcreteImage) (h : img.recheck = .ok q) :
    (q.procs.map (·.decl.name)).Nodup := by
  obtain ⟨_,accepted,rfl⟩ := img.recheck_prepared h
  exact Admission.prepared_unique accepted

end Vive.Core

