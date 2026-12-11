-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Wire.Transport
import Vive.Core.Result

/-! Each declared input consumes one JSON value and yields one transport word. -/

namespace ViveProofs.Wire
open Lean Vive.Surface Vive.Surface.Driver

/-- One binding per parameter, in declaration order, with no extra values. -/
inductive Arguments (env : TypeEnv) : List (String × Ty) → List Json → List UInt64 → Prop
  | nil : Arguments env [] [] []
  | cons (arg : Binding env ty val w) (rest : Arguments env ps vs ws) :
      Arguments env ((name,ty)::ps) (val::vs) (w::ws)

theorem Arguments.length (h : Arguments env ps vs ws) :
    ps.length = vs.length ∧ vs.length = ws.length := by
  induction h <;> simp_all

private theorem map_list (params : List (String × Ty)) (values : List Json) (words : List UInt64)
    (same : params.length = values.length) :
    ((params.zip values).mapM fun ((name,ty),v) => bindWord env path site name ty v) = .ok words ↔
    Arguments env params values words := by
  induction params generalizing values words with
  | nil =>
    cases values with
    | cons => simp at same
    | nil =>
      constructor
      · intro e; cases e; exact .nil
      · intro e; cases e; rfl
  | cons p ps ih =>
    obtain ⟨name,ty⟩ := p
    cases values with
    | nil => simp at same
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at same
      rw [List.zip_cons_cons, List.mapM_cons]
      constructor
      · intro ok
        obtain ⟨w, read, ok⟩ := Vive.Core.Result.bind_ok ok
        obtain ⟨ws, tail, eq⟩ := Vive.Core.Result.bind_ok ok
        cases eq
        exact .cons ((bindWord_iff ..).1 read) ((ih _ _ same).1 tail)
      · intro h
        cases h with
        | cons arg rest =>
          dsimp only
          rw [(bindWord_iff env path site name ..).2 arg, (ih _ _ same).2 rest]
          rfl

theorem boundWords_iff (env : TypeEnv) (fn : CheckedFunction) (vs : Array Json) (ws : Array UInt64) :
    boundWords env fn vs = .ok ws ↔ env.isScalar fn.result ∧ Arguments env fn.params.toList vs.toList ws.toList := by
  unfold boundWords
  by_cases size : vs.size = fn.params.size
  · simp only [size, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [Array.mapM_eq_mapM_toList, Array.toList_zip]
    let read := (fn.params.toList.zip vs.toList).mapM fun ((name,ty),v) => bindWord env fn.path fn.decl.name.toSite name ty v
    have same : fn.params.toList.length = vs.toList.length := size.symm
    have sameList := map_list (env := env) (path := fn.path) (site := fn.decl.name.toSite)
      fn.params.toList vs.toList ws.toList same
    rw [← sameList]
    by_cases result : env.isScalar fn.result = true
    · simp only [result, ↓reduceIte, true_and]
      change ((List.toArray <$> read) >>= pure) = .ok ws ↔ read = .ok ws.toList
      rw [bind_pure]
      cases read with
      | error e => constructor <;> intro h <;> contradiction
      | ok xs =>
        change Except.ok xs.toArray = Except.ok ws ↔ Except.ok xs = Except.ok ws.toList
        rw [Except.ok.injEq, Except.ok.injEq, ← Array.toList_inj]
    · simp only [result, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
      intro ok
      obtain ⟨_, _, invalid⟩ := Vive.Core.Result.bind_ok ok
      contradiction
  · simp [size]
    constructor
    · intro ok
      contradiction
    · intro h
      exact (size h.2.length.1.symm).elim

end ViveProofs.Wire
