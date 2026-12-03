-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Support

/-! A ground typing visits the same call heads as every other
    derivation of the expression. Evidence that each head is
    unambiguous can therefore move between assignments, even
    when their argument and result types differ. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Discovery

def Refines (first next final : Contracts) :=
  ∀ t xs x ys y, first t xs x → next t ys y → final t ys y

variable {first next final : Contracts}

theorem Refines.term (refs : Refines first next final) (witness : Value first Γ e x) (typed : Value next Δ e y) :
    Value final Δ e y := by
  induction witness generalizing Δ y with
  | name _ => cases typed with | name hit => exact .name hit
  | number => exact .number
  | boolean => cases typed; exact .boolean
  | launch _ ih => cases typed with | launch h => exact .launch (ih h)
  | await _ ih => cases typed with | await h => exact .await (ih h)
  | unary _ _ ih => cases typed with | unary h op => exact .unary (ih h) op
  | binary _ _ _ lhs rhs => cases typed with | binary a b op => exact .binary (lhs a) (rhs b) op
  | @call t xs x args signature arity _ children =>
    cases typed with
    | call known_ size each =>
      refine .call (refs _ _ _ _ _ signature known_) size ?_
      rintro ⟨arg,u⟩ mem
      obtain ⟨z,hit⟩ := zip_includes (ys := xs) (by simpa using arity) (List.of_mem_zip mem).1
      exact children (arg,z) hit (each (arg,u) mem)

theorem Refines.block (refs : Refines first next final) (witness : Block lang first x Γ xs Γ')
    (typed : Block lang next y Δ xs Δ') : Block lang final y Δ xs Δ' := by
  induction witness using Block.rec (motive_1 := fun _ stmt _ _ =>
    ∀ {left right}, Step lang next y left stmt right → Step lang final y left stmt right) generalizing Δ Δ' with
  | bind src _ t => cases t with | bind init anchor => exact .bind (refs.term src init) anchor
  | capture src t => cases t with | capture init => exact .capture (refs.term src init)
  | ret src t => cases t with | ret value => exact .ret (refs.term src value)
  | bare t => cases t; exact .bare
  | transfer t => cases t; exact .transfer
  | branch src _ _ l r t => cases t with | branch cond a b => exact .branch (refs.term src cond) (l a) (r b)
  | loop src _ ih t => cases t with | loop cond b => exact .loop (refs.term src cond) (ih b)
  | count src _ ih t => cases t with | count limit b => exact .count (refs.term src limit) (ih b)
  | nested _ ih t => cases t with | nested b => exact .nested (ih b)
  | nil => cases typed; exact .nil
  | cons _ _ first rest => cases typed with | cons x xs => exact .cons (first x) (rest xs)

theorem forgets : Refines (clear lang hs) (clear lang hs) hs := fun _ _ _ _ _ _ h => h.2

theorem clarifies : Refines (clear lang first) hs (clear lang hs) := fun _ _ _ _ _ w h => ⟨w.1,h⟩

end ViveProofs.Inference.Headers.Guarded
