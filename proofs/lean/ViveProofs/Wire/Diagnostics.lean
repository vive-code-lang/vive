-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Wire.Arguments

/-! Binding errors for a scalar signature name the entry site and use S_INPUT. -/

namespace ViveProofs.Wire
open Lean Vive.Surface Vive.Surface.Driver

def InputError (path : String) (site : Site) (e : String) : Prop :=
  ∃ message, (failAt path site "S_INPUT" message : Except String Unit) = .error e

private theorem inputError_of_failure (h : (failAt path site "S_INPUT" message : Except String α) = .error e) :
    InputError path site e :=
  ⟨message, congrArg Except.error (Except.error.inj h)⟩

theorem bindWord_error {env : TypeEnv} (scalar : env.isScalar ty)
    (failed : bindWord env path site name ty v = .error e) : InputError path site e := by
  unfold bindWord at failed
  split at failed
  · split at failed
    · contradiction
    · exact inputError_of_failure failed
  · rename_i ht
    have isNum : (env.domain ty).isSome := by simpa [TypeEnv.isScalar, ht] using scalar
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp isNum
    simp only [hd] at failed
    cases value : inputInteger? v with
    | none =>
      simp only [value] at failed
      exact inputError_of_failure failed
    | some n =>
      simp only [value] at failed
      split at failed <;> split at failed <;> first
      | contradiction
      | exact inputError_of_failure failed

private theorem map_error {xs : List α} {f : α → Except String β} (err : xs.mapM f = .error e) :
    ∃ a ∈ xs, f a = .error e := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at err
    cases h : f a with
    | error msg =>
      rw [h] at err
      cases err
      exact ⟨a, by simp, h⟩
    | ok b =>
      cases rest : xs.mapM f with
      | ok ws => rw [h,rest] at err; contradiction
      | error msg =>
        rw [h,rest] at err
        cases err
        obtain ⟨v,hv,hf⟩ := ih rest
        exact ⟨v, List.mem_cons_of_mem _ hv, hf⟩

theorem boundWords_error {env : TypeEnv} {fn : CheckedFunction}
    (params : ∀ p ∈ fn.params, env.isScalar p.2) (result : env.isScalar fn.result)
    (err : boundWords env fn vs = .error e) : InputError fn.path fn.decl.name.toSite e := by
  simp only [boundWords, result, ↓reduceIte, pure_bind, bind_pure] at err
  split at err
  · exact inputError_of_failure err
  rw [Array.mapM_eq_mapM_toList, Array.toList_zip] at err
  let f : (String × Ty) × Json → Except String UInt64 :=
    fun ((name,ty),v) => bindWord env fn.path fn.decl.name.toSite name ty v
  let args := fn.params.toList.zip vs.toList
  change List.toArray <$> args.mapM f = .error e at err
  cases read : args.mapM f with
  | ok ws => rw [read] at err; contradiction
  | error msg =>
    rw [read] at err
    cases err
    obtain ⟨⟨p,v⟩, member, fail⟩ := map_error read
    exact bindWord_error (params p (Array.mem_toList_iff.mp (List.of_mem_zip member).1)) fail

/-- On the supported signature class, any violation of the binding relation
    produces a located input error. This covers both wrong arity and malformed values. -/
theorem rejection_iff {env : TypeEnv} {fn : CheckedFunction}
    (params : ∀ p ∈ fn.params, env.isScalar p.2) (result : env.isScalar fn.result) (args : Array Json) :
    (∃ e, boundWords env fn args = .error e ∧ InputError fn.path fn.decl.name.toSite e) ↔
      ¬ ∃ ws, Arguments env fn.params.toList args.toList ws := by
  constructor
  · rintro ⟨e, err, _⟩ ⟨ws, h⟩
    have ok := (boundWords_iff env fn args ws.toArray).mpr ⟨result,h⟩
    rw [err] at ok
    contradiction
  · intro invalid
    cases h : boundWords env fn args with
    | error msg => exact ⟨msg, rfl, boundWords_error params result h⟩
    | ok ws => exact (invalid ⟨_,((boundWords_iff ..).mp h).2⟩).elim

end ViveProofs.Wire
