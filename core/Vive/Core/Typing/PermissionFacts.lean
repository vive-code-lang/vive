-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Anchors
import Vive.Core.Typing.Rules

/-! The permissions of an admitted instruction and its declaration
    exclude implicit removal of descriptors and copying of scoped positions. -/
namespace Vive.Core.Typing

theorem declared_forget {g : Env} (bound : i < g.slots.size) (derive_ : (g.slot i).derivedForget.isSome) :
    (Requirements.Property.forget,g.ty i) ∈ declaredUses g := by
  have mem := g.member bound
  unfold declaredUses
  apply List.mem_flatMap.mpr
  refine ⟨g.slot i,?_,?_⟩
  · exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
  · simp [derive_,Env.ty]

theorem forget_permission (boundary : Boundary g n) (bound : i < g.slots.size) (derive_ : (g.slot i).derivedForget.isSome) :
    (Requirements.Property.forget,g.ty i) ∈ n.permissions :=
  boundary.2.1 _ (declared_forget bound derive_)

theorem used_permission (typed : WellTyped p root n) (reach : Reached p root n q pc)
    (fetch : q.code[pc]? = some (.step op y z)) (used : duty ∈ usedBy (env p q.decl n.plan) op) : duty ∈ n.permissions := by
  obtain ⟨_,_,_,_,_,_,_,got,ok,_⟩ := reachable_typed typed reach
  cases Option.some.inj (fetch.symm.trans got)
  apply ok.2.2
  cases h : Instr.faultArgsWith (fun name _ => n.faulty.contains name) (.step op y z) <;> simp only [needs,h]
  all_goals try apply List.mem_append_left
  all_goals cases op <;> first | exact used | contradiction

private theorem no_forget {t : Ty} (loan : t.isLoan) : Requirements.Property.children rs .forget t = none := by
  cases t <;> first | rfl | contradiction

theorem Closed.protects {g : Env} (closed : Closed g.records ps) (permits : ∀ v ∈ declaredUses g, v ∈ ps)
    (bound : i < g.slots.size) (loan : (g.ty i).isLoan) : forgettable (g.slot i) = false := by
  have absent : (g.slot i).derivedForget.isSome = false := by
    cases found : (g.slot i).derivedForget.isSome <;> try rfl
    have granted := permits _ (declared_forget bound found)
    obtain ⟨_,children,_⟩ := closed _ (Std.HashSet.mem_toList.mpr granted)
    change Requirements.Property.children g.records .forget (g.ty i) = some _ at children
    rw [no_forget loan] at children
    contradiction
  unfold forgettable
  rw [absent]
  unfold Env.ty at loan
  cases ty : (g.slot i).ty <;> rw [ty] at loan <;> first | contradiction | rfl

theorem protected_loan (typed : WellTyped p root n) (mem : q ∈ p.procs) :
    let g := env p q.decl n.plan
    i < g.slots.size → (g.ty i).isLoan → forgettable (g.slot i) = false :=
  fun bound loan => typed.permissions.protects (typed.atProc _ mem).1.2.1 bound loan

theorem copy_unscoped (legal : Requirements.Property.children rs .duplicate t = some xs) : t.scopedRoots? rs = none := by
  cases t <;> first | rfl | contradiction | skip
  obtain ⟨_,known,_,plain,_⟩ := derived_fields (.inl rfl) legal
  exact nominal_unscoped known plain

def NoScopedCopies (g : Env) (op : Op) :=
  ∀ t, (.duplicate,t) ∈ usedBy g op → t.scopedRoots? g.records = none

instance : Decidable (NoScopedCopies g op) :=
  decidable_of_iff (∀ v ∈ usedBy g op, v.1 = .duplicate → (v.2.scopedRoots? g.records).isNone) (by
    constructor
    · exact fun h t hit => Option.isNone_iff_eq_none.mp (h _ hit rfl)
    rintro h ⟨d,t⟩ hit rfl
    exact Option.isNone_iff_eq_none.mpr (h t hit))

theorem Closed.noScopedCopies {g : Env} (closed : Closed g.records ps) (permits : ∀ v ∈ usedBy g op, v ∈ ps) :
    NoScopedCopies g op := by
  intro t used
  obtain ⟨_,children,_⟩ := closed _ (Std.HashSet.mem_toList.mpr (permits _ used))
  exact copy_unscoped children

theorem WellTyped.noScopedCopies (typed : WellTyped p root n) (reach : Reached p root n q pc)
    (fetch : q.code[pc]? = some (.step op y z)) : NoScopedCopies (env p q.decl n.plan) op :=
  typed.permissions.noScopedCopies (fun _ => used_permission typed reach fetch)

end Vive.Core.Typing
