-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Words

/-! A derivation suffix contains at least one supported use. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
open Grammar.Rule (ref many)
open Physical.Nominal (operation Derivations)
open Vive.Core (ValueUse)

private theorem use (r : Rules g) (u : ValueUse) : Written g (ref "derived-use") [operation u] :=
  (Written.lit _).grant (r.forms _ _ (by cases u <;> simp [operation,shapes]))

private theorem ops (r : Rules g) (xs : List ValueUse) : Written g (many (ref "derived-use")) (xs.map operation) :=
  Written.many (fun _ m => let ⟨u,_,e⟩ := List.mem_map.mp m; e ▸ use r u)

theorem derives (r : Rules g) (h : Derivations words ds) : Written g (opt "derived-uses") words := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,ne,_⟩
  · exact Written.absent
  cases ds with
  | nil => contradiction
  | cons u us =>
    have list := (use r u).seq (ops r us)
    exact (((Written.lit "derive").seq list).grant (r.forms "derived-uses" uses (by simp [shapes]))).present

theorem ending (r : Rules g) (h : Derivations words ds) : Written g tail (words ++ ["\n"]) :=
  (r.derives h).seq Written.nl

end ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
