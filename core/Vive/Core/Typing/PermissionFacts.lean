-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Anchors

/-! The permissions of an admitted instruction and its declaration
    exclude implicit removal of descriptors and copying of scoped positions. -/
namespace Vive.Core.Typing

theorem forget_permission (boundary : Boundary g n) (bound : i < g.slots.size) (derive_ : (g.slot i).derivedForget.isSome) :
    (Duty.forget,g.ty i) ∈ n.permissions := by
  have mem := g.member bound
  apply boundary.2.1
  unfold declaredUses
  apply List.mem_flatMap.mpr
  refine ⟨g.slot i,?_,?_⟩
  · exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
  · simp [derive_,Env.ty]

theorem used_permission (typed : WellTyped p root n) (reach : Reached p root n q pc)
    (fetch : q.code[pc]? = some (.step op y z)) (used : duty ∈ usedBy (env p q.decl n.plan) op) : duty ∈ n.permissions := by
  obtain ⟨_,_,_,_,_,_,_,got,ok,_⟩ := reachable_typed typed reach
  cases Option.some.inj (fetch.symm.trans got)
  apply ok.2.2
  cases h : Instr.faultArgsWith (fun name _ => n.faulty.contains name) (.step op y z) <;> simp only [needs,h]
  all_goals try apply List.mem_append_left
  all_goals cases op <;> first | exact used | contradiction

private theorem no_forget {t : Ty} (loan : t.isLoan) : Duty.children rs .forget t = none := by
  cases t <;> first | rfl | contradiction

theorem protected_loan (typed : WellTyped p root n) (mem : q ∈ p.procs) :
    let g := env p q.decl n.plan
    i < g.slots.size → (g.ty i).isLoan → forgettable (g.slot i) = false := by
  intro g bound loan
  have absent : (g.slot i).derivedForget.isSome = false := by
    cases found : (g.slot i).derivedForget.isSome <;> try rfl
    have granted := forget_permission (typed.atProc _ mem).1 bound found
    obtain ⟨_,children,_⟩ := typed.permissions _ (Std.HashSet.mem_toList.mpr granted)
    change Duty.children p.records .forget (g.ty i) = some _ at children
    rw [no_forget loan] at children
    contradiction
  unfold forgettable
  rw [absent]
  unfold Env.ty at loan
  cases ty : (g.slot i).ty <;> rw [ty] at loan <;> first | contradiction | rfl

theorem Duty.copy_unscoped (legal : Duty.children rs .copy t = some xs) : t.scopedRoots? rs = none := by
  cases t <;> first | rfl | contradiction | skip
  obtain ⟨r,known,ok⟩ := Option.bind_eq_some.mp legal
  apply nominal_unscoped known
  simp [Option.bind_eq_some,guard] at ok
  exact ok.1.2.2.2

def NoScopedCopies (g : Env) (op : Op) :=
  ∀ t, (.copy,t) ∈ usedBy g op → t.scopedRoots? g.records = none

theorem WellTyped.noScopedCopies (typed : WellTyped p root n) (reach : Reached p root n q pc)
    (fetch : q.code[pc]? = some (.step op y z)) : NoScopedCopies (env p q.decl n.plan) op := by
  intro t used
  have grant := used_permission typed reach fetch used
  obtain ⟨_,children,_⟩ := typed.permissions _ (Std.HashSet.mem_toList.mpr grant)
  exact Duty.copy_unscoped children

end Vive.Core.Typing
