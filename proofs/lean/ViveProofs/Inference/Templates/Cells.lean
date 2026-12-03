-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Instances
import ViveProofs.Inference.Persistence.Parameters

/-! The authored types of a closed instance enter its solver
    signature even when earlier calls have created or merged cells.
    The ground-type cache is the invariant needed for this allocation.
    Later equations and defaulting retain the exact input and result. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Parser (Reads)
open Persistence (Formal query Update Interned Retains Recorded)
open Unification (Store)

def Cells (s : Store) (ps : List Formal) (ts : List Ty) := (Headers.vars ps).map (query s) = ts.map some

theorem Cells.grow (known : Cells s ps ts) (later : Retains s z) : Cells z ps ts := by
  induction ps generalizing ts with
  | nil => exact known
  | cons p ps ih =>
    cases ts with
    | nil => cases known
    | cons t ts =>
      obtain ⟨value, tail⟩ := List.cons.inj known
      exact (List.cons.injEq ..).mpr ⟨later.known value, ih tail⟩

private theorem chosen (slots : Headers.Chosen s fs ps z) (good : Interned s)
    (each : fs.map (·.2.1) = ts.map some) : Update s z ∧ Cells z ps ts := by
  induction slots generalizing ts with
  | nil => exact ⟨.refl _, each⟩
  | @cons i u fields slots z s name ty mode first _ ih =>
    cases ts with
    | nil => cases each
    | cons t ts =>
      obtain ⟨hit, more⟩ := List.cons.inj each
      change ty = some t at hit
      subst ty
      have one := good.fresh_value t
      have before := Update.fresh s (some t)
      rw [first] at one before
      obtain ⟨later, tail⟩ := ih (before.interned good) more
      have val := later.retains.known one
      exact ⟨before.then later, (List.cons.injEq ..).mpr ⟨val, tail⟩⟩

def Contract (s : Store) (sig : Signature) (t : NumericTemplate) (arg : Ty) :=
  Cells s sig.params.toList (inputTypes t arg).toList ∧ query s sig.result = some (outputType t arg)

theorem Contract.grow (h : Contract s sig t arg) (later : Retains s z) : Contract z sig t arg :=
  ⟨h.1.grow later, later.known h.2⟩

private theorem value_mode (env : TypeEnv) (r : TypeRef) : paramType env r .value = env.resolve r := by
  unfold paramType
  split <;> first | rfl | contradiction

theorem ClosedTypes.inputs (h : ClosedTypes env t arg w.function) :
    (Headers.source env w).inputs.map (·.2.1) = (inputTypes t arg).toList.map some := by
  have e := congrArg Array.toList h.2.2.1
  rw [Array.toList_map, Array.toList_map] at e
  rw [← e]
  simp only [Headers.source, Headers.sourceParameter, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p mem
  rw [h.2.1 p (Array.mem_toList.mp mem)]
  simp only [value_mode]

theorem ClosedTypes.output (h : ClosedTypes env t arg w.function) :
    (Headers.source env w).result = some (outputType t arg) := by
  obtain ⟨ref, found, eq⟩ := Option.map_eq_some.mp h.2.2.2
  simp [Headers.source, Headers.sourceResult, found, eq]

theorem formals_closed (ok : Reads (Elaboration.formals w) q sig z) (good : Interned q.store)
    (types : ClosedTypes q.env t arg w.function) : Contract z.store sig t arg := by
  obtain ⟨middle, ps, out⟩ := (Headers.formals_ok ok).1
  obtain ⟨before, params⟩ := chosen ps good types.inputs
  have res := (before.interned good).fresh_value (outputType t arg)
  have later := Retains.fresh middle (some (outputType t arg))
  rw [types.output] at out
  rw [out] at res later
  exact ⟨params.grow later, res⟩

def PublishedTypes (t : NumericTemplate) (arg : Ty) (f : CheckedFunction) :=
  f.params.map Prod.snd = inputTypes t arg ∧ f.result = outputType t arg

private theorem some_inj {xs ys : List Ty} (eq : xs.map some = ys.map some) : xs = ys := by
  have out := congrArg (List.map (Option.getD · Ty.rawWord)) eq
  simpa [Function.comp_def] using out

theorem Contract.published (h : Contract q.store (Persistence.header q f) t arg) (checked : Recorded q f) :
    PublishedTypes t arg f := by
  have params := checked.params.values.symm.trans h.1
  refine ⟨?_, Option.some.inj (checked.result.symm.trans h.2)⟩
  rw [← Array.toList_inj, Array.toList_map]
  apply some_inj
  simpa [Function.comp_def] using params

end ViveProofs.Inference.Templates
