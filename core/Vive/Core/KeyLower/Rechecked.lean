-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Headers
import Vive.Core.Check.CallableOrder
import Vive.Core.Check.ProviderOrigin
import Vive.Core.Check.Visibility
import Vive.Core.FloatFamilyProof

/-! Parameters of a concretely reconstructed body through the ordinary
    declaration and lexical binding passes. -/
namespace Vive.Core.KeyLower
open Check Result

private theorem staged (h : StagedResults.expand d = .ok r) : r.params = d.params := by
  simp only [StagedResults.expand, pure_bind] at h
  repeat' first | split at h | contradiction | obtain ⟨_, _, h⟩ := bind_ok h
  all_goals cases h; rfl

private theorem value (h : ValueInputs.expand d = .ok r) : r.params = d.params := by
  obtain ⟨source, expanded, h⟩ := bind_ok h
  rw [← staged expanded]
  simp only [pure_bind] at h
  split at h
  · cases h; rfl
  split at h
  · contradiction
  split at h
  · contradiction
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  cases h
  rfl

private theorem recheck (h : ValueInputs.recheck d = .ok r) : r.params = d.params := by
  unfold ValueInputs.recheck at h
  split at h <;> first | exact staged h | exact value h

private def Pending (d : Proc) := d.params = [] ∨ (d.floatFamily ∧ d.nativeLeaf = none)
private def Forward (ds : List Proc) := ∀ d ∈ ds, Pending d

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
  | forward native ps _ _ =>
    have mono := (input d hit).resolve_right (fun ⟨_, no⟩ => by rw [no] at native; contradiction)
    exact .inl (ps.trans mono)

private theorem unexpanded (done : ExclusiveSlices.lower p hs es name retain = .ok (q,ws,none,rs)) : q = p := by
  simp only [ExclusiveSlices.lower, pure_bind] at done
  split at done
  · repeat' obtain ⟨_, _, done⟩ := bind_ok done
    cases done
  · cases done
    rfl

private theorem bound_params (initial : Headers p)
    (done : Admission.bindBodies p true {} none = .ok bound) (simple : bound.authored = none) :
    ∀ d ∈ bound.source.procs, d.params = [] := by
  obtain ⟨trace⟩ := Admission.scope_trace done
  have src : Forward trace.expanded := by
    intro q hit
    obtain ⟨d, original, made⟩ := mapM_produced trace.expand hit
    simp only [Admission.expandInput, ↓reduceIte] at made
    split at made
    · split at made
      · rename_i family
        cases made
        exact (initial _ original).imp_right fun h => ⟨family, h.2⟩
      · cases made
        exact .inl rfl
    · rename_i missing
      cases expanded : ValueInputs.recheck d <;> simp [atSource, Except.mapError, expanded] at made
      cases made
      exact .inl ((recheck expanded).trans ((initial _ original).resolve_right (fun ⟨ty, _⟩ => by
        cases eq : d.byteMap <;> simp [eq] at *)))
  have lower := trace.split
  rw [simple] at lower
  have start := trace.bind
  rw [unexpanded lower] at start
  have headers := installed (joined src trace.providers) start
  intro q member
  obtain ⟨d,hit,origin⟩ := trace.owned member
  cases origin with
  | ordinary plain shape =>
    rw [shape]
    exact (headers d hit).resolve_right (fun h => plain h.1)
  | family _ _ made selected =>
    obtain ⟨_,x,y,_,rfl,left,right⟩ := FloatFamilies.materialized _ _ _ made
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at selected
    rcases selected with rfl|rfl
    · exact left.noTypeArguments
    · exact right.noTypeArguments

private theorem declared (rs : List Record) (d : Proc) : (Admission.declaredContract rs d).params = d.params := by
  unfold Admission.declaredContract
  split <;> rfl

/-- Rechecking a concrete image retains its substituted headers when the
    child-slice authoring pass introduces no additional declarations. -/
theorem ConcreteImage.recheck_parameters (image : ConcreteImage)
    (concrete : Headers image.program) (done : image.recheck = .ok checked)
    (ordinary : ∀ b, Admission.bindBodies image.program true {} none = .ok b → b.authored = none)
    (member : q ∈ checked.procs) : q.decl.params = [] := by
  obtain ⟨unit, prepared, rfl⟩ := image.recheck_prepared done
  have names := Admission.prepared_contracts prepared
  obtain ⟨bound, got, prepared⟩ := bind_ok prepared
  have params := bound_params concrete got (ordinary _ got)
  obtain ⟨⟨_,_⟩,_,prepared⟩ := bind_ok prepared
  cases prepared
  have owns := List.mem_map_of_mem (f := fun q : CheckedProc => Admission.contract q.decl) member
  rw [names] at owns
  obtain ⟨d, src, eq⟩ := List.mem_map.mp owns
  have shape := (congrArg Proc.params eq.symm).trans (declared _ _)
  exact shape.trans (params d src)

end Vive.Core.KeyLower
