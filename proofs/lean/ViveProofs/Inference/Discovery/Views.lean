-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Signatures
import ViveProofs.Inference.Traversal

/-! The current typed CPU profile uses procedure-local checks under
    S-MODULE-023. An original private view slot may receive the exact
    prepared nominal type whose finalizer consumes it and returns a
    scalar Result. The historical S-INFER-008/009 qualifications also
    constrained the other inputs and the helper's own result. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface

open Ownership.Signatures Traversal

instance : LawfulBEq ParamMode where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> cases h <;> rfl
  rfl := by intro a; cases a <;> rfl

def Copyable (env : TypeEnv) (t : Ty) :=
  Ownership.coreType? env t = none ∧ env.hasResident t = false ∧
    (env.isRecord t = true ∨ env.isOutcome t = true ∨ env.isScalar t = true)

theorem inferred_value (env : TypeEnv) (t : Ty) :
    inferredValue env t = true ↔ Copyable env t := by
  simp only [inferredValue, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, Copyable, and_assoc, or_assoc]

def ViewHeader (d : Decl) (f : FunctionDecl) :=
  d.isPublic = false ∧ f.typeParameters = #[] ∧ (∃ body, f.body = .statements body) ∧
    ∃ i, ∃ h : i < f.params.size, f.params[i].mode = .view ∧ f.params[i].type = none

theorem private_header (d : Decl) (f : FunctionDecl) :
    privateViewInference d f = true ↔ ViewHeader d f := by
  simp only [privateViewInference, Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff,
    Array.any_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, ViewHeader, and_assoc]
  cases f.body <;> simp

def Finalizer (env : TypeEnv) (ty : Ty) (sig : FunctionType) :=
  (∃ p, sig.params = #[(p, ty)]) ∧ sig.modes = #[.take] ∧
    ∃ ok err, sig.result = .result ok err ∧ env.isScalar ok = true ∧ env.isScalar err = true

/-- The source nominal is looked up by name. Even two nominals with
    the same Core carrier require their own valid finalizer signatures. -/
def Retained (env : TypeEnv) (ty : Ty) :=
  ∃ name carrier final sig, ty = .named name ∧ env.ownerTypes[name]? = some carrier ∧
    env.pendingRoots[name]? = none ∧ env.resources[name]? = some (some final) ∧
    env.signatures[final]? = some sig ∧ Finalizer env ty sig

private theorem unique_formal (ps : Array (String × Ty)) (t : Ty) :
    (ps.size == 1 && ps[0]?.any (fun p => p.2 == t)) = true ↔ ∃ name, ps = #[(name, t)] := by
  simp only [Bool.and_eq_true, beq_iff_eq, Array.size_eq_one_iff]
  constructor
  · rintro ⟨⟨⟨name, ty⟩, rfl⟩, eq⟩
    exact ⟨name, by simpa using eq⟩
  · rintro ⟨name, rfl⟩
    simp

private theorem finalizer_ok (env : TypeEnv) (ty : Ty) (sig : FunctionType) :
    (sig.params.size == 1 && sig.params[0]?.any (fun p => p.2 == ty) && sig.modes == #[.take] &&
      (match sig.result with | .result a b => env.isScalar a && env.isScalar b | _ => false)) = true ↔
      Finalizer env ty sig := by
  rw [Bool.and_eq_true, Bool.and_eq_true, unique_formal, beq_iff_eq]
  unfold Finalizer
  cases sig.result <;> simp [and_assoc]

private theorem present {m : Std.HashMap String α} (h : m[k]? = some v) : k ∈ m := by
  rw [Std.HashMap.mem_iff_contains, Std.HashMap.contains_eq_isSome_getElem?, h]
  rfl

theorem inferred_resource (env : TypeEnv) (ty : Ty) :
    inferredViewResource env ty = true ↔ Retained env ty := by
  unfold inferredViewResource Retained
  cases ty <;> simp [TypeEnv.isResource, Ty.spelling, Id.run, Std.HashMap.contains_eq_isSome_getElem?]
  rename_i name
  cases c : env.ownerTypes[name]? <;> cases p : env.pendingRoots[name]? <;>
    cases r : env.resources[name]? <;> simp_all
  all_goals try simp [present p]
  rename_i _ final
  cases final <;> simp_all
  rename_i f
  cases s : env.signatures[f]? <;> simp_all
  rw [if_pos ⟨present r, present c⟩]
  exact finalizer_ok ..

end ViveProofs.Inference.Discovery
