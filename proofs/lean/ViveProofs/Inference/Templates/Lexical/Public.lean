-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Lexical.Statements

/-! An exported template has distinct parameter names and passes a
    lexical check in which every path through its top-level block returns. -/

namespace ViveProofs.Inference.Templates.Lexical

open Vive.Surface Vive.Surface.Elaboration

open Elaboration.Templates (Locals Definitions)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

def Public (env : TypeEnv) (defs : Definitions) (t : NumericTemplate) :=
  ∃ fn body initial last, t.decl.value = .function fn ∧ fn.body = .statements body ∧
    Chain Binds {} (fn.params.toList.map (·.name)) initial ∧
    ScopedBlock env defs t.binder.text 0 initial body.toList last ∧ last.terminal = true

theorem preflight_iff (env : TypeEnv) (defs : Definitions) (t : NumericTemplate) :
    Elaboration.Templates.preflight env defs t = .ok () ↔ Public env defs t := by
  have args (xs : Array ParamDecl) := (chain Binds).fold (map := ParamDecl.name) (xs := xs)
    (f := fun s p => Elaboration.Templates.introduce t.path s p.name)
    (fun s p _ u => introduces t.path s p.name u)
  unfold Elaboration.Templates.preflight Public
  cases t.decl.value <;> try {simp}
  rename_i fn
  cases fn with
  | mk types params result effects exits block span =>
    cases block <;> try {simp}
    simp only [bind_ok,args,block_scoped]
    simp [failAt,pure,Except.pure]

end ViveProofs.Inference.Templates.Lexical
