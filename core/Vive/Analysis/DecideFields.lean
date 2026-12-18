-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive

-- Reduce constructor equality to equality of each field. Deciding the
-- simplified proposition via an iff keeps the result reducible by the kernel.
scoped macro "decideFields" a:ident b:ident elem:ident args:ident : tactic =>
  `(tactic|
    cases $a:ident <;> cases $b:ident <;>
      refine @decidable_of_iff _ _ (by conv => rhs; simp; rfl) ?_ <;>
      repeat' first
        | infer_instance
        | refine @instDecidableAnd _ _ ?_ ?_
        | exact $elem:ident _ _
        | exact $args:ident _ _)

end Vive
