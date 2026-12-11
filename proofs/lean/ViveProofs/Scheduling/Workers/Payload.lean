-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Payload

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency

abbrev Fields := Array (String × Ty)
abbrev Variants := Array (String × Array Ty)

def Unowned (env : TypeEnv) (t : Ty) := t.spelling ∉ env.ownerTypes

/-- A worker payload has a finite derivation. Every nominal layer is
    unowned. The rule for a sum covers every arm, including empty payloads. -/
inductive Copyable (env : TypeEnv) : Ty → Prop where
  | scalar (free : Unowned env (.named n)) (decl : n = "Bool" ∨ (env.domain (.named n)).isSome) :
      Copyable env (.named n)
  | record (free : Unowned env (.named n)) (decl : env.records[n]? = some fs)
      (fields : fs ≠ #[]) (all : ∀ f ∈ fs, Copyable env f.2) : Copyable env (.named n)
  | variant (free : Unowned env (.named n)) (decl : env.sums[n]? = some arms)
      (all : ∀ arm ∈ arms, ∀ t ∈ arm.2, Copyable env t) : Copyable env (.named n)
  | result (free : Unowned env (.result a b)) (ok : Copyable env a) (err : Copyable env b) :
      Copyable env (.result a b)

private theorem layer_named (env : TypeEnv) (f : Ty → Bool) (n) :
    Payload.layer env f (.named n) ↔ Unowned env (.named n) ∧
      ((n = "Bool" ∨ (env.domain (.named n)).isSome) ∨
       (∃ fs : Fields, env.records[n]? = some fs ∧ fs ≠ #[] ∧ ∀ t ∈ fs, f t.2) ∨
       (∃ arms : Variants, env.sums[n]? = some arms ∧ ∀ arm ∈ arms, ∀ t ∈ arm.2, f t)) := by
  unfold Payload.layer TypeEnv.isScalar TypeEnv.isRecord TypeEnv.fields TypeEnv.isOutcome TypeEnv.alternatives
  simp only [Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.contains_eq_isSome_getElem?,
    Bool.and_eq_true,Bool.or_eq_true,Array.all_eq_true_iff_forall_mem]
  cases env.records[n]? <;> cases env.sums[n]? <;> simp [Unowned,or_assoc,and_assoc]

private theorem layer_result (env : TypeEnv) (f : Ty → Bool) (a b) :
    Payload.layer env f (.result a b) ↔ Unowned env (.result a b) ∧ f a ∧ f b := by
  simp [Unowned,Std.HashMap.contains_eq_isSome_getElem?,Payload.layer,
    TypeEnv.isScalar,TypeEnv.isRecord,TypeEnv.isOutcome,TypeEnv.alternatives,TypeEnv.domain]

open Lean.Order
open scoped Vive.Surface.Concurrency.Payload

theorem copyable_sound (env) : ∀ t, copyable env t → Copyable env t := by
  refine copyable.fixpoint_induct env (fun f => ∀ t, f t → Copyable env t) ?_ ?_
  · apply admissible_pi_apply (fun t (b : Bool) => b → Copyable env t)
    intro t
    apply admissible_flatOrder
    intro h
    cases h
  · intro f ih t h
    cases t with
    | named n =>
      obtain ⟨free,sc|⟨fs,d,nonempty,all⟩|⟨arms,d,all⟩⟩ := (layer_named env f n).mp h
      · exact .scalar free sc
      · exact .record free d nonempty (fun field mem => ih _ (all field mem))
      · exact .variant free d (fun arm mem t ht => ih _ (all arm mem t ht))
    | result a b =>
      obtain ⟨free,ha,hb⟩ := (layer_result env f a b).mp h
      exact .result free (ih _ ha) (ih _ hb)
    | _ => simp [Payload.layer,TypeEnv.isScalar,TypeEnv.domain,TypeEnv.isRecord,TypeEnv.isOutcome] at h

theorem Copyable.accepted (h : Copyable env t) : copyable env t := by
  induction h with
  | scalar free sc =>
    rw [copyable,layer_named]
    exact ⟨free,.inl sc⟩
  | record free d nonempty _ ih =>
    rw [copyable,layer_named]
    exact ⟨free,.inr (.inl ⟨_,d,nonempty,ih⟩)⟩
  | variant free d _ ih =>
    rw [copyable,layer_named]
    exact ⟨free,.inr (.inr ⟨_,d,ih⟩)⟩
  | result free _ _ iha ihb =>
    rw [copyable,layer_result]
    exact ⟨free,iha,ihb⟩

theorem copyable_iff (env t) : copyable env t ↔ Copyable env t :=
  ⟨copyable_sound env t,Copyable.accepted⟩

theorem Copyable.unowned (h : Copyable env t) : Unowned env t := by
  cases h <;> assumption

theorem Copyable.value (h : Copyable env t) : (∃ n, t = .named n) ∨ (∃ a b, t = .result a b) := by
  cases h <;> simp

theorem copyable_result (env a b) :
    Copyable env (.result a b) ↔ Unowned env (.result a b) ∧ Copyable env a ∧ Copyable env b := by
  rw [←copyable_iff,copyable,layer_result,copyable_iff,copyable_iff]

/-- The launch error has a named numeric declaration whose only value is zero. -/
def Parent (env : TypeEnv) (t : Ty) :=
  ∃ a n, t = .result a (.named n) ∧ Copyable env a ∧ env.domains[n]? = some (.interval 0 0)

private theorem singleton (d : Option NumericDomain) :
    d.any (fun v => v.lower == 0 && v.upper == 0) ↔ d = some (.interval 0 0) := by
  cases d with
  | none => simp
  | some v =>
    cases v with
    | interval lo hi => simp [NumericDomain.lower,NumericDomain.upper]
    | integer r =>
      rcases r with ⟨s,w⟩
      cases s <;> cases w <;>
        simp [NumericDomain.upper,Vive.Core.IntRep.upper,Vive.Core.IntRep.bits,Vive.Core.IR.WordWidth.bits]

private theorem declared_zero (env : TypeEnv) (n : String) :
    env.domain (.named n) = some (.interval 0 0) ↔ env.domains[n]? = some (.interval 0 0) := by
  simp only [TypeEnv.domain]
  cases env.domains[n]? <;> simp
  cases h : Intrinsic.lookup? n env.declared with
  | none => simp
  | some b =>
    cases b <;> simp

theorem parent_result_iff (env t) : parentResult env t ↔ Parent env t := by
  cases t with
  | result a b =>
    rw [parentResult,Bool.and_eq_true,copyable_iff,singleton]
    cases b <;> first | solve | simp [Parent,declared_zero,and_assoc] | simp [Parent,TypeEnv.domain,and_assoc]
  | _ => simp [Parent,parentResult]

end ViveProofs.Scheduling.Workers
