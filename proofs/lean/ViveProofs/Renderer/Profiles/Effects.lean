-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Program
import ViveProofs.Renderer.Hosted.Coupling

/-! Two physical steps are related when they make the same host
    request or take a paired local step. One side can take a pure
    administrative step before the matching effect. -/
namespace ViveProofs.Renderer.Profiles
open Vive.C.Scalar
open Foreign (Query BlockEffect)

abbrev Relation := Program.State → Program.State → Prop

export Renderer.Coupling (Joint forward backward)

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

end ViveProofs.Renderer.Profiles
