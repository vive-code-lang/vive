-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Block
import ViveProofs.Inference.Origins.Binding
import Vive.Surface.Elaboration.Bodies

/-! The function entry records each formal parameter and initializes lexical visibility in declaration order. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

abbrev Formal := Token × Var × ParamMode

def names (sig : Elaboration.Signature) := sig.params.toList.map Prod.fst

inductive Source (parameters : List Token) (fn : FunctionDecl) : Key → Token → Prop
  | parameter (present : t ∈ parameters) : Source parameters fn t.toSite.key t
  | body (written : fn.body = .statements xs) (edge : Block parameters.reverse xs.toList k t) : Source parameters fn k t

def addParameter (item : Formal) (_ : Unit) : Solve (ForInStep Unit) := do
  Elaboration.bind item.1 item.2.1 false true
  return .yield ()

private def add (bs : Scope) (item : Formal) := item.1 :: bs

private theorem order (xs : List Formal) (bs : Scope) : xs.foldl add bs = (xs.map Prod.fst).reverse ++ bs := by
  induction xs generalizing bs with
  | nil => rfl
  | cons x xs ih => simp [add,ih]

theorem arguments (sig : Elaboration.Signature) (fn : FunctionDecl) :
    Achieves (Source (names sig) fn) [] (names sig).reverse (forIn sig.params () addParameter) := by
  have init : (names sig).reverse = sig.params.toList.foldl add [] := by rw [order];simp [names]
  rw [init]
  apply loop (needs := fun _ _ => True) (universal _ (by simp))
  intro param hit prev bs _
  have ok : introduces (Source (names sig) fn) param.1 :=
    .parameter (List.mem_map.mpr ⟨param,Array.mem_toList.mpr hit,rfl⟩)
  exact proceed (bind_at ok) (fun _ => yield_ok ())

end ViveProofs.Inference.Origins
