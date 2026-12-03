-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Program

/-! Two physical steps are related when they make the same host
    request or take a paired local step. One side can take a pure
    administrative step before the matching effect. -/
namespace ViveProofs.Renderer.Profiles
open Vive.C.Scalar
open Foreign (Query BlockEffect)

abbrev Relation := Program.State → Program.State → Prop

inductive Joint (rel : Relation) : BlockEffect → BlockEffect → Prop where
  | pure (paired : rel s t) : Joint rel (.pure s) (.pure t)
  | query {q q' : Query} (name : q.symbol = q'.symbol) (args : q.arguments = q'.arguments)
      (after_ : ∀ reply, rel (q.resume reply) (q'.resume reply)) : Joint rel (.query q) (.query q')

inductive Macro (rel : Relation) (cs : List String) : BlockEffect → BlockEffect → Prop where
  | once (ok : Joint rel fast slow) : Macro rel cs fast slow
  | twice (ok : Joint rel fast (Foreign.effect cs worker current stack)) : Macro rel cs fast (.pure (.running worker current stack))

inductive Sync (rel : Relation) (out : Store → Store) (xs ys : List String) : Program.State → Program.State → Prop where
  | done : Sync rel out xs ys (.returned ok (out s)) (.returned ok s)
  | stuck : Sync rel out xs ys .undefined .undefined
  | active (pair : Macro rel ys (Foreign.effect xs w cur hs) (Foreign.effect ys v other cs)) :
      Sync rel out xs ys (.running w cur hs) (.running v other cs)

structure System (rel : Relation) (out : Store → Store) (xs ys : List String) : Prop where
  stuck : rel .undefined .undefined
  inspect : ∀ {s t}, rel s t → Sync rel out xs ys s t

variable {rel : Relation} {host : Foreign.Host σ} {a b : BlockEffect}

theorem forward (same : Joint rel a b) (fired : Foreign.Step host a s next final) :
    ∃ out, Foreign.Step host b s out final ∧ rel next out := by
  cases fired with
  | pure eq =>
    cases eq; cases same
    rename_i after_
    exact ⟨_,.pure rfl,after_⟩
  | query eq response =>
    cases eq; cases same
    rename_i q name args after_
    rw [name,args] at response
    exact ⟨_,.query rfl response,after_ _⟩

theorem backward (same : Joint rel a b) (fired : Foreign.Step host b s next final) :
    ∃ out, Foreign.Step host a s out final ∧ rel out next := by
  cases fired with
  | pure eq =>
    cases eq; cases same
    rename_i after_
    exact ⟨_,.pure rfl,after_⟩
  | query eq response =>
    cases eq; cases same
    rename_i q name args after_
    rw [←name,←args] at response
    exact ⟨_,.query rfl response,after_ _⟩

end ViveProofs.Renderer.Profiles
