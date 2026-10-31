-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Disposal.Issued

namespace Vive.Values.ProcInstance

/-- A finite path from a root along the actual selected calls. It may revisit a procedure. -/
inductive Reach (roots : List ProcInstance) (callees : ProcInstance → Result (List ProcInstance)) :
    ProcInstance → Prop where
  | root (member : current ∈ roots) : Reach roots callees current
  | step (before : Reach roots callees current) (called : callees current = .ok children)
      (member : child ∈ children) : Reach roots callees child

private theorem Scan.covered (run : Scan callees pending seen found) :
    ∀ i, i ∈ seen ∨ i ∈ pending → i ∈ found := by
  induction run with
  | finish =>
    intro i member
    simpa using member
  | skip known _ ih =>
    intro i member
    rcases member with prior | scheduled
    · exact ih _ (.inl prior)
    · rcases List.mem_cons.mp scheduled with rfl | later
      · exact ih _ (.inl (List.contains_iff_mem.mp known))
      · exact ih _ (.inr later)
  | visit _ _ _ ih =>
    intro i member
    rcases member with prior | scheduled
    · exact ih _ (.inl (List.mem_cons_of_mem _ prior))
    · rcases List.mem_cons.mp scheduled with rfl | later
      · exact ih _ (.inl List.mem_cons_self)
      · exact ih _ (.inr (List.mem_append.mpr (.inr later)))

private theorem Scan.expanded (run : Scan callees pending seen found) :
    ∀ i ∈ found, i ∈ seen ∨ ∃ cs, callees i = .ok cs ∧ ∀ j ∈ cs, j ∈ found := by
  induction run with
  | finish =>
    intro i member
    exact .inl (by simpa using member)
  | skip _ _ ih => exact ih
  | visit _ called tail ih =>
    intro i member
    rcases ih i member with prior | checked
    · rcases List.mem_cons.mp prior with rfl | old
      · exact .inr ⟨_,called,fun j hj => tail.covered j (.inr (List.mem_append.mpr (.inl hj)))⟩
      · exact .inl old
    · exact .inr checked

private theorem Scan.origins (run : Scan callees pending seen found)
    (scheduled : ∀ i ∈ pending, Reach roots callees i)
    (visited : ∀ i ∈ seen, Reach roots callees i) :
    ∀ i ∈ found, Reach roots callees i := by
  induction run with
  | finish => simpa using visited
  | skip _ _ ih => exact ih (fun i member => scheduled i (List.mem_cons_of_mem _ member)) visited
  | visit _ called _ ih =>
    have first := scheduled _ List.mem_cons_self
    apply ih
    · intro i member
      rcases List.mem_append.mp member with child | rest
      · exact .step first called child
      · exact scheduled i (List.mem_cons_of_mem _ rest)
    · intro i member
      rcases List.mem_cons.mp member with rfl | old
      · exact first
      · exact visited _ old

private theorem Scan.no_duplicates (run : Scan callees pending seen found) (initial : seen.Nodup) :
    found.Nodup := by
  induction run with
  | finish => simpa [List.Nodup,List.pairwise_reverse,ne_comm] using initial
  | skip _ _ ih => exact ih initial
  | visit fresh _ _ ih =>
    apply ih
    exact List.nodup_cons.mpr ⟨fun mem => by rw [List.contains_iff_mem.mpr mem] at fresh; contradiction,initial⟩

/-- A successful ordinary worklist returns every reachable instance exactly once,
    and its actual callee list is closed for every returned instance. -/
theorem reachableFromRoots_exact (returned : reachableFromRoots roots callees = .ok found) :
    found.Nodup ∧ (∀ i, i ∈ found ↔ Reach roots callees i) ∧
      ∀ i ∈ found, ∃ cs, callees i = .ok cs ∧ ∀ j ∈ cs, j ∈ found := by
  have run := reachableFromRoots_scan returned
  have closed : ∀ i ∈ found, ∃ cs, callees i = .ok cs ∧ ∀ j ∈ cs, j ∈ found := by
    intro i hi
    simpa using run.expanded i hi
  refine ⟨run.no_duplicates (by simp),?_,closed⟩
  intro i
  constructor
  · apply run.origins (fun _ hi => .root hi) (by simp)
  · intro reachable
    induction reachable with
    | root mem => exact run.covered _ (.inr mem)
    | step _ called member ih =>
      obtain ⟨cs,actual,included⟩ := closed _ ih
      cases Except.ok.inj (called.symm.trans actual)
      exact included _ member

end Vive.Values.ProcInstance

namespace Vive.Values

/-- A path from a monomorphic source entry along concretely selected callees. -/
def Checked.MethodPath (p : Checked) : ProcInstance → Prop :=
  ProcInstance.Reach (p.procs.filterMap fun q =>
    if q.decl.params.isEmpty then some ⟨q.decl.name,[]⟩ else none) p.methodCallees

theorem Checked.MethodPath.entry {p : Checked} (declared : q ∈ p.procs)
    (closed : q.decl.params.isEmpty = true) : p.MethodPath ⟨q.decl.name,[]⟩ :=
  .root (List.mem_filterMap.mpr ⟨q,declared,by simp [closed]⟩)

theorem Checked.MethodPath.call {p : Checked} (reached : p.MethodPath parent)
    (body : p.findProc? parent.name = some proc)
    (called : proc.calleesAt (proc.decl.params.zip parent.types) = .ok requested)
    (selected : p.selectCallees requested = .ok children) (member : child ∈ children) :
    p.MethodPath child := by
  apply ProcInstance.Reach.step reached _ member
  simp only [Checked.methodCallees,body,called,selected,Bind.bind,Except.bind,Except.mapError]

/-- The method checker visits precisely the source-rooted concrete call paths. -/
theorem Checked.methodInstances_exact {p : Checked}
    (enabled : p.methods.isEmpty = false) (reported : p.methodInstances = .ok found) :
    found.Nodup ∧ (∀ i, i ∈ found ↔ p.MethodPath i) ∧
      ∀ i ∈ found, ∃ children, p.methodCallees i = .ok children ∧ ∀ j ∈ children, j ∈ found := by
  simp only [Checked.methodInstances,enabled,Bool.false_eq_true,if_false,pure_bind] at reported
  exact ProcInstance.reachableFromRoots_exact reported

namespace Disposal
open AdmissionInstances

/-- Normal source acceptance supplies the same concrete instantiation to both
    method preparation and the disposal pass for a reachable default call. -/
theorem checked_default_path {program : Program} {raw : Checked}
    (accepted : check program = .ok raw) (row : raw.methods.lookup callee = some implementations)
    (hasDefault : implementations.hasDefault = true) (path : raw.MethodPath inst) :
    ∃ sources instances safe visits origins,
      SafetyImage raw safe visits ∧ raw.methodInstances = .ok instances ∧
      prepare raw instances sources = .ok (safe,visits,origins) ∧ inst ∈ instances := by
  have registered : (callee,implementations) ∈ raw.methods := by
    obtain ⟨before,after,listed,_⟩ := List.lookup_eq_some_iff.mp row
    rw [listed]
    simp
  have enabled : raw.methods.any (·.2.hasDefault) = true :=
    List.any_eq_true.mpr ⟨_,registered,hasDefault⟩
  have nonempty : raw.methods.isEmpty = false := by
    cases h : raw.methods with
    | nil => simp [h] at enabled
    | cons => rfl
  obtain ⟨safe,visits,image⟩ := checked_safety_image accepted
  have complete := image
  obtain ⟨sources,instances,enumerated,route,_,_⟩ := image
  obtain ⟨origins,prepared⟩ := (by simpa [enabled] using route :
    ∃ origins, prepare raw instances sources = .ok (safe,visits,origins))
  exact ⟨sources,instances,safe,visits,origins,complete,enumerated,prepared,
    ((Checked.methodInstances_exact nonempty enumerated).2.1 inst).mpr path⟩

/-- Reachability from an actual monomorphic entry suffices for exact default
    dispatch and resource exclusion at the specialized checked slot. -/
theorem reached_default_disposal {program : Program} {raw : Checked}
    (accepted : check program = .ok raw) (row : raw.methods.lookup callee = some implementations)
    (hasDefault : implementations.hasDefault = true)
    (miss : implementations.targets.lookup (actualTypes bindings types) = none)
    (path : raw.MethodPath (ProcInstance.ofCall callee types bindings))
    (typed : (ProcInstance.ofCall callee types bindings).types.isEmpty = false) :
    ∃ sources instances safe visits origins,
      raw.methodInstances = .ok instances ∧ prepare raw instances sources = .ok (safe,visits,origins) ∧
      ∀ {proc : CheckedProc} {original : Proc} {i : Nat} {slot : Slot}, (raw.procs.zip sources).find? (fun pair => pair.1.decl.name == callee) =
          some (proc,original) → proc.decl.slots[i]? = some slot →
        ∃ (symbol : String) (copy : CheckedProc),
          raw.selectMethod (ProcInstance.ofCall callee types bindings) = .ok (ProcInstance.ofCall callee types bindings) ∧
          calls raw.methods (nameInstances raw instances) bindings (.step (.call callee types args windows) yes no) =
            .step (.call symbol [] args windows) yes no ∧ safe.findProc? symbol = some copy ∧
          ∀ {faulty : CallRestrictions} {sites : List Analysis.Site} {chosen : Analysis.Site},
            safe.callRestrictions visits false = .ok faulty →
            copy.filterMapReachable (Analysis.select safe faulty) = .ok sites → chosen ∈ sites →
            copy.decl.slots[i]!.ty ∈ Analysis.localTypes copy chosen →
            ¬ OwnsResource raw.records (slot.ty.subst (proc.decl.params.zip (ProcInstance.ofCall callee types bindings).types)) := by
  obtain ⟨sources,instances,safe,visits,origins,image,enumerated,prepared,member⟩ :=
    checked_default_path accepted row hasDefault path
  refine ⟨sources,instances,safe,visits,origins,enumerated,prepared,?_⟩
  intro proc original i slot source atSlot
  exact resolved_default_disposal image prepared row hasDefault miss member typed source atSlot

end Disposal
end Vive.Values
