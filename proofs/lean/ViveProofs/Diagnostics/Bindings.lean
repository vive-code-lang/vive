-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Cache
import ViveProofs.Diagnostics.Admission

/-! VC-018. First failing declaration in actual Core admission.
    The binding phase may introduce additional local procedures.
    The first error in that linked order reaches the public caller. -/
namespace ViveProofs.Diagnostics.Bindings
open Vive.Core Admission

abbrev First (b : BoundBodies) (env : Imports) (memo : Option Memo) (excluded : Std.HashSet String) :=
  FirstError (Cache.inspect b env memo excluded) b.locals

theorem bound_error_iff (b : BoundBodies) (env : Imports) (memo : Option Memo) (excluded : Std.HashSet String) :
    b.check env memo excluded = .error msg ↔ ∃ i, First b env memo excluded i msg := by
  unfold First
  rw [←Cache.batch_error_iff]
  unfold BoundBodies.check
  cases (b.batch env).check b.locals memo excluded with
  | error => simp [bind,Except.bind]
  | ok value => obtain ⟨_,_⟩ := value; simp [bind,Except.bind,pure,Except.pure]

theorem prepare_error_iff (p : Program) (recheck : Bool) (env : Imports) (memo : Option Memo)
    (excluded : Std.HashSet String) :
    prepareBindings p recheck env memo excluded = .error msg ↔
      bindBodies p recheck env memo = .error msg ∨
        ∃ b i, bindBodies p recheck env memo = .ok b ∧ First b env memo excluded i msg := by
  unfold prepareBindings
  cases bindBodies p recheck env memo <;> simp [bind,Except.bind,bound_error_iff]

/-- Earlier declarations were accepted. The next one fails at the
    indicated stage and issues its diagnostic through the batch,
    irrespective of whether a cache is enabled. -/
theorem first_of_resolution (order : b.locals = earlier ++ decl :: rest)
    (prior : earlier.mapM (Cache.inspect b env memo excluded) = .ok results)
    (local_ : (decl.nativeLeaf.isSome || decl.isMethod) = false)
    (failure : Bodies.Failure b.source (Diagnostics.Cache.calls b env) b.methods decl phase msg) :
    First b env memo excluded earlier.length msg := by
  have bad := (Bodies.resolve_error_iff decl).mpr ⟨local_,phase,failure⟩
  unfold First
  rw [order]
  exact FirstError.from_prefix earlier prior (Cache.unmasked b bad)

theorem checkBindings (ready : bindBodies p recheck env memo = .ok b)
    (first : First b env memo excluded i msg) :
    Admission.checkBindings p recheck finish env memo excluded = .error msg := by
  have err := (prepare_error_iff p recheck env memo excluded).mpr (Or.inr ⟨b,i,ready,first⟩)
  unfold Admission.checkBindings
  rw [err]
  rfl

theorem package (ready : bindBodies p false env (some memo) = .ok b)
    (first : First b env (some memo) {} i msg) :
    checkPackage p env memo = .error msg := checkBindings ready first

theorem admitted (ready : bindBodies p false {} none = .ok b) (first : First b {} none {} i msg) :
    Vive.Core.check p = .error msg := by
  unfold Vive.Core.check withChecked withCheckedBindings
  exact checkBindings ready first

/-- The file loader issues precisely the first body diagnostic once its
    modules, declarations, configuration and binding have succeeded. -/
theorem fromFiles (capture : files.modules = .ok modules) (decls : Vive.Frontend.declarations modules = .ok d)
    (config : configure d.program = .ok p) (ready : bindBodies p false {} none = .ok b)
    (first : First b {} none {} i msg) :
    Vive.Compiler.fromFiles files configure = .error msg := by
  exact (fromFiles_error_iff files configure).mpr
    ⟨.admit,.admit ((Surface.modules_iff files modules).mp capture) decls config (admitted ready first)⟩

/-- A per-PC resolution failure suffices to derive the actual error
    returned to the loader, including the location and context. -/
theorem fromFiles_instruction (capture : files.modules = .ok modules)
    (decls : Vive.Frontend.declarations modules = .ok ds) (config : configure ds.program = .ok p)
    (ready : bindBodies p false {} none = .ok bound) (order : bound.locals = earlier ++ d :: rest)
    (prior : earlier.mapM (Cache.inspect bound {} none {}) = .ok results)
    (local_ : (d.nativeLeaf.isSome || d.isMethod) = false) (sent : Check.dispatch bound.calls d = .ok q)
    (matched : Check.matchCalls bound.source.records bound.calls q = .ok (worker,names))
    (prep : Check.Elaboration.prepare bound.source bound.calls bound.methods worker names = .ok body)
    (err : Resolution.At (resolution bound.source bound.calls ((Diagnostics.Cache.calls bound {}).apply body)) pc line built why msg) :
    Vive.Compiler.fromFiles files configure = .error s!"{line.location}: {why}" := by
  rw [←err.reported]
  exact fromFiles capture decls config ready
    (first_of_resolution order prior local_ (.resolve sent matched prep err))

end ViveProofs.Diagnostics.Bindings
