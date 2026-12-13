-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ValueInputs.Origin
import Vive.Core.KeyLower.Headers
import Vive.Core.Check.CallableOrder
import Vive.Core.Check.ProviderOrigin
import Vive.Core.Check.Visibility

/-! Parameters of a concretely reconstructed body through the ordinary
    declaration and lexical binding passes. -/
namespace Vive.Core.KeyLower
open Check Result

private theorem recheck (h : ValueInputs.recheck d = .ok r) : (r.name,r.params) = (d.name,d.params) := by
  rw [ValueInputs.recheck_preserved h]

theorem rechecking_name (done : Admission.expandInput true d = .ok out) : out.name = d.name := by
  simp only [Admission.expandInput,↓reduceIte] at done
  split at done
  · cases done; rfl
  exact (Prod.mk.inj (recheck (Result.of_mapError done))).1

private def Forward (ds : List Proc) := ∀ d ∈ ds, d.params = []

private theorem installed (f : Forward ds) (h : ProcedureScope.bind ds stable = .ok scope) : Forward scope.procs := by
  rw [(ProcedureScope.bind_lexical h).ordered]
  intro q hit
  obtain ⟨d, member, rfl⟩ := List.mem_map.mp hit
  rw [ProcedureScope.installed_shape h member]
  exact f d member

private theorem joined (input : Forward p.procs) (done : parallelProviders p [] = .ok q) : Forward q.procs := by
  intro r mem
  obtain ⟨d,hit,shape⟩ := parallel_origin done r mem
  cases shape with
  | body eq => rw [eq]; exact input d hit
  | forward _ ps _ _ => exact ps.trans (input d hit)

theorem bound_params (initial : Headers p)
    (done : Admission.bindBodies p true {} none = .ok bound) :
    ∀ d ∈ bound.source.procs, d.params = [] := by
  obtain ⟨trace⟩ := Admission.scope_trace done
  have src : Forward trace.expanded := by
    intro q hit
    obtain ⟨d, original, made⟩ := mapM_produced trace.expand hit
    simp only [Admission.expandInput, Admission.initialFrame, ↓reduceIte] at made
    split at made
    · cases made; rfl
    · rename_i missing
      cases expanded : ValueInputs.recheck d <;> simp [atSource, Except.mapError, expanded] at made
      cases made
      exact (Prod.mk.inj (recheck expanded)).2.trans ((initial _ original).resolve_right (fun ⟨ty, _⟩ => by
        cases eq : d.byteMap <;> simp [eq] at *))
  have start := trace.bind
  rw [trace.rechecked.1] at start
  have headers := installed (joined src trace.providers) start
  intro q member
  obtain ⟨d,hit,origin⟩ := trace.owned member
  rw [origin.decl]
  exact headers d hit

private theorem declared (rs : List Record) (d : Proc) : (Admission.declaredContract rs d).params = d.params := by
  unfold Admission.declaredContract
  split <;> rfl

/-- Rechecking a concrete image retains its substituted headers. -/
theorem ConcreteImage.recheck_parameters (image : ConcreteImage)
    (concrete : Headers image.program) (done : image.recheck = .ok checked)
    (member : q ∈ checked.procs) : q.decl.params = [] := by
  obtain ⟨unit, prepared, rfl⟩ := image.recheck_prepared done
  have names := Admission.prepared_contracts prepared
  obtain ⟨bound, got, prepared⟩ := bind_ok prepared
  have params := bound_params concrete got
  obtain ⟨⟨_,_⟩,_,prepared⟩ := bind_ok prepared
  cases prepared
  have owns := List.mem_map_of_mem (f := fun q : CheckedProc => Admission.contract q.decl) member
  rw [names] at owns
  obtain ⟨d, src, eq⟩ := List.mem_map.mp owns
  have shape := (congrArg Proc.params eq.symm).trans (declared _ _)
  exact shape.trans (params d src)

end Vive.Core.KeyLower
