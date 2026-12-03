-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Headers
import Vive.Core.Check.CallableOrder
import Vive.Core.SourceScope.Visibility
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

private theorem pushed (old : Forward (xs : Array Proc).toList) (d : Pending p) :
    Forward (xs.push p).toList := by
  rw [Array.push_toList]
  exact List.forall_mem_append.mpr ⟨old, by simpa using d⟩

private abbrev Names := Std.HashMap (String × String) String
private def PendingWorkers (s : MProd (Array Line) (MProd Names (Array Proc))) := Forward s.2.2.toList
private def Joined (s : MProd Names (MProd (Array Proc) (Array Proc))) := Forward s.2.1.toList ∧ Forward s.2.2.toList

private theorem joined (input : Forward p.procs) (done : parallelProviders p [] = .ok q) : Forward q.procs := by
  simp only [parallelProviders, pure_bind] at done
  split at done <;> try {cases done; exact input}
  split at done <;> try {cases done; exact input}
  obtain ⟨scope, base, done⟩ := bind_ok done
  obtain ⟨extended, empty, done⟩ := bind_ok done
  have := Except.ok.inj (show Except.ok scope = .ok extended from empty)
  subst extended
  have concrete (origin n) (d) (found : (scope.resolve origin n).toOption = some d)
      (native : d.nativeLeaf.isSome) : d.params = [] := by
    cases hit : scope.resolve origin n <;> simp [hit, Except.toOption] at found
    cases found
    have ready := installed input base _ ((ProcedureScope.bind_lexical base).resolves hit)
    exact ready.resolve_right (fun ⟨_, none_⟩ => by rw [none_] at native; contradiction)
  obtain ⟨⟨names, old, extra⟩, loop, done⟩ := bind_ok done
  cases done
  rw [Array.toList_append]
  unfold Forward
  rw [List.forall_mem_append]
  apply forIn_inv loop Joined (by simp [Joined, Forward])
  intro d member state out inv step
  have original := input d member
  split at step
  · cases step
    exact ⟨pushed inv.1 original, inv.2⟩
  obtain ⟨⟨_,_,batch⟩, body, step⟩ := bind_ok step
  cases step
  refine ⟨pushed inv.1 original, ?_⟩
  rw [Std.Range.forIn_eq_forIn_range'] at body
  apply forIn_inv body PendingWorkers inv.2
  intro pc _ state out inv step
  split at step <;> try {cases step; exact inv}
  split at step <;> try {cases step; exact inv}
  split at step <;> try {cases step; exact inv}
  obtain ⟨⟨_,_,batch⟩, body, step⟩ := bind_ok step
  cases step
  apply forIn_inv body PendingWorkers inv
  intro n _ state out inv step
  split at step <;> try {cases step; exact inv}
  split at step <;> try {cases step; exact inv}
  rename_i callee found
  split at step <;> try {cases step; exact inv}
  rename_i native
  have mono := concrete _ _ _ found native
  split at step
  · cases step; exact inv
  obtain ⟨_,_,step⟩ := bind_ok step
  cases step
  exact pushed inv (.inl mono)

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
  unfold Admission.bindBodies at done
  obtain ⟨sources, read, done⟩ := bind_ok done
  have src : Forward sources := by
    intro q hit
    obtain ⟨d, original, made⟩ := mapM_produced read hit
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
  obtain ⟨parallel, prov, done⟩ := bind_ok done
  obtain ⟨⟨input,workers,authored,residents⟩, lower, done⟩ := bind_ok done
  obtain ⟨base,start,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨locals,loop,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  cases authored
  case some _ =>
    obtain ⟨_,_,done⟩ := bind_ok done
    cases done
    contradiction
  simp only [pure_bind] at done
  cases done
  cases unexpanded lower
  have headers := installed (joined src prov) start
  have complete : ∀ d ∈ locals, d.params = [] := by
    apply forIn_inv loop (fun xs => ∀ d ∈ xs, d.params = []) (by simp)
    intro d member state out prior step
    split at step
    · obtain ⟨bodies,accepted,step⟩ := bind_ok step
      obtain ⟨_,x,y,_,rfl,left,right⟩ := FloatFamilies.materialized _ _ _ accepted
      simp only [List.forIn_cons, List.forIn_nil, pure_bind] at step
      cases step
      exact List.forall_mem_cons.mpr ⟨right.noTypeArguments,
        List.forall_mem_cons.mpr ⟨left.noTypeArguments,prior⟩⟩
    · rename_i ordinary
      have params := (headers d member).resolve_right (fun h => ordinary h.1)
      repeat' first | obtain ⟨_,_,step⟩ := bind_ok step | split at step
      all_goals cases step
      all_goals exact List.forall_mem_cons.mpr ⟨params,prior⟩
  simpa using complete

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
