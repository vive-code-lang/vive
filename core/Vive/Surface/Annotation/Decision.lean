-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Annotation

namespace Vive.Surface.Annotation

private theorem runs {p : Prop} {c : Check p} {k : PLift p → Except Failure α} :
    (c >>= k).isOk ↔ c.isOk ∧ ∀ h, (k h).isOk := by
  cases c with
  | error msg => simp [Bind.bind,Except.bind,Except.isOk,Except.toBool]
  | ok witness =>
    change (k witness).isOk ↔ true = true ∧ _
    exact ⟨fun ok => ⟨rfl,fun p => Subsingleton.elim witness p ▸ ok⟩, fun h => h.2 _⟩

private theorem checked (p : Prop) [Decidable p] : (require site reason p).isOk ↔ p := by
  by_cases h : p <;> simp [require,h,Except.isOk,Except.toBool]

private theorem done (a : α) : (pure a : Except Failure α).isOk := rfl

private theorem all_ok {p : α → Prop} (xs : List α) (check : ∀ x ∈ xs, Check (p x))
    (inputs : ∀ x h, (check x h).isOk) : (each xs check).isOk := by
  induction xs with
  | nil => exact done _
  | cons a more ih =>
    rw [each.eq_2, runs]
    exact ⟨inputs ..,fun _ => runs.mpr ⟨ih _ (fun _ _ => inputs ..), fun _ => done _⟩⟩

private theorem select_ok (h : Selected c t n sig) : (select c t n sig).isOk := by
  unfold select
  cases h with
  | monomorphic eq missing =>
    split
    · simp only [runs,checked,done,eq,true_and,implies_true]
    · next _ got => cases missing.symm.trans got
  | instanceOf found same origin specialized =>
    split
    · next got => cases found.symm.trans got
    · next o got =>
      cases Option.some.inj (got.symm.trans found)
      obtain ⟨request,h,hit⟩ := origin
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp h
      simp only [runs,checked,done,same,specialized,true_and,implies_true,and_true,
        Array.any_eq_true,decide_eq_true_eq]
      intro _
      exact ⟨i,hi,hit⟩

private theorem application_ok (h : Application c t args target out) : (application c t args target out).isOk := by
  cases h with
  | constructor tag payload =>
    let scope : Elaboration.Calls.Scope := ⟨c.env,none,{},{}⟩
    have hit := (Elaboration.Calls.tag_iff scope (some _) t _ _).mpr ⟨rfl,tag⟩
    unfold application
    simp only [runs,checked,done,payload,implies_true,and_true]
    exact hit
  | record name record inputs =>
    unfold application
    simp only [runs,checked,done,name,record,inputs,implies_true,and_true]
  | conversion name numeric input vals =>
    subst args
    unfold application
    simp only [runs,checked,done,name,implies_true,and_true,true_and]
    simpa using And.intro numeric input
  | procedure found sel inputs =>
    unfold application
    dsimp only
    split
    · next missing => cases found.symm.trans missing
    · next sig got =>
      cases Option.some.inj (got.symm.trans found)
      simp only [runs,select_ok sel,checked,done,inputs,implies_true,and_true]
  | lanes op full inputs =>
    unfold application
    dsimp only
    split
    · next missing => cases op.symm.trans missing
    · next lane got =>
      cases Option.some.inj (got.symm.trans op)
      simp only [runs,checked,done,inputs,implies_true,and_true]
      exact full

theorem Typed.accepted (h : Typed c vars e) : (derive c vars e).isOk := by
  induction h
  all_goals rw [derive.eq_def]
  all_goals simp only [ordinary,runs,checked,done,and_true,implies_true]
  case call seen valid width actuals ih =>
    split
    · next k eq =>
      cases Option.some.inj (Option.some.inj (eq.symm.trans seen))
      simp only [runs,checked,done,implies_true,and_true]
      exact ⟨all_ok _ _ ih,fun _ => ⟨application_ok valid,fun _ => width⟩⟩
    · next no => exact (no _ seen).elim
  case matchValue seen input all patterns arms first rest =>
    exact ⟨seen,fun _ => ⟨first,fun _ => ⟨all,fun _ =>
      ⟨all_ok _ _ (fun x m => (checked _).mpr (patterns x m)), fun _ => all_ok _ _ rest⟩⟩⟩⟩
  all_goals repeat' first | assumption | apply And.intro | intro _

theorem Block.accepted (h : Block c vars xs) : (block c vars xs).isOk := by
  induction h
  all_goals rw [block.eq_def]
  all_goals simp only [runs,checked,done,implies_true,and_true]
  case launch worker valid payload rest ih =>
    split
    · next _ _ got =>
      cases Option.some.inj (got.symm.trans worker)
      simp only [runs,checked,done,implies_true,and_true]
      exact ⟨valid,fun _ => ⟨payload.accepted,fun _ => ih⟩⟩
    · next absent => cases worker.symm.trans absent
  case bind simple value bound ann rest ih =>
    split
    · next _ _ got => cases simple.symm.trans got
    · simp only [runs,checked,done,implies_true,and_true]
      exact ⟨value.accepted,fun _ => ⟨⟨bound,ann⟩,fun _ => ih⟩⟩
  case owner value output bound rest ih =>
    refine ⟨value.accepted,fun _ => ?_⟩
    split
    · next absent => cases output.symm.trans absent
    · next _ got =>
      cases Option.some.inj (got.symm.trans output)
      simp only [runs,checked,done,implies_true,and_true]
      exact ⟨bound,fun _ => ih⟩
  case assignField value bound found record field rest ih =>
    refine ⟨value.accepted,fun _ => ?_⟩
    split
    · next absent => cases bound.symm.trans absent
    · next _ got =>
      cases Option.some.inj (got.symm.trans bound)
      simp only [runs,checked,done,implies_true,and_true]
      exact ⟨⟨found,record,field⟩,fun _ => ih⟩
  case matchValue input all patterns bodies rest allBodies ih =>
    exact ⟨input.accepted,fun _ => ⟨all,fun _ =>
      ⟨all_ok _ _ (fun x m => (checked _).mpr (patterns x m)), fun _ =>
        ⟨all_ok _ _ allBodies,fun _ => ih⟩⟩⟩⟩
  all_goals repeat' first | assumption | apply And.intro | intro _ | exact Typed.accepted (by assumption)

/-- Completeness is relative to the annotated, resolved body. It excludes
    any search for a different assignment or a different source program. -/
theorem certify_iff (types : TypeEnv) (templates : Instances) (fn : CheckedFunction) :
    (certify types templates fn).isOk ↔ WellTyped types templates fn := by
  constructor
  · cases certify types templates fn with
    | ok cert => exact fun _ => cert.body
    | error _ => intro bad; cases bad
  · rintro ⟨decl,sig,stmts,defined,body,known,head,ground,typed⟩
    unfold certify
    dsimp only
    split
    · next f eq =>
      cases DeclValue.function.inj (eq.symm.trans defined)
      split
      · next xs eq =>
        cases FunctionBody.statements.inj (eq.symm.trans body)
        split
        · next absent => cases known.symm.trans absent
        · next found eq =>
          cases Option.some.inj (eq.symm.trans known)
          simp only [runs,checked,done,implies_true,and_true]
          exact ⟨head,fun _ => ⟨ground,fun _ => typed.accepted⟩⟩
      · next negative => exact (negative _ body).elim
    · next negative => exact (negative _ defined).elim

end Vive.Surface.Annotation
