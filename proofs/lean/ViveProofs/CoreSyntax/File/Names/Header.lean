-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Names.Initial
import ViveProofs.CoreSyntax.Delimiter

/-! A nominal substitution changes the structured frame and preserves
    the original procedure header and body. -/
namespace ViveProofs.CoreSyntax.File.Names
open Vive.Source
open Vive.Surface.Frame (TypeNames)

theorem procedureHeader (env : TypeNames) (sig : d.procedure = some p) :
    (env.declaration d resolved).header = d.header := by
  unfold TypeNames.declaration
  simp only [Id.run,sig,pure_bind]
  split <;> rfl

theorem signatureTag (env : TypeNames) (sig : d.procedure = some p) (kw : d.words.head? = some k) :
    (env.declaration d).words.head? = some k := by
  rw [Declaration.words,procedureHeader env sig]
  exact kw

theorem append_rows (env : TypeNames) (sig : d.procedure = some p) (rows : Array Line) :
    env.declaration {d with body := rows} = {env.declaration d with body := rows} := by
  unfold TypeNames.declaration
  simp only [Id.run,sig,pure_bind]
  split
  · rw [←sig]; rfl
  · rfl

theorem extends_body (env : TypeNames) (sig : d.procedure = some p) :
    env.declaration (extended d line) = extended (env.declaration d) line := by
  unfold TypeNames.declaration extended
  simp only [Id.run,sig,pure_bind]
  split
  · rw [←sig]; rfl
  · rfl

theorem body (env : TypeNames) (sig : d.procedure = some p) : (env.declaration d).body = d.body := by
  unfold TypeNames.declaration
  simp only [Id.run,sig,pure_bind]
  split <;> rfl

theorem header (env : TypeNames) (d : Declaration) : (env.coreBody d).header = d.header := by
  unfold TypeNames.coreBody
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem block (env : TypeNames) (d : Declaration) : ProcedureBlock (env.coreBody d) ↔ ProcedureBlock d := by
  unfold ProcedureBlock Declaration.words
  rw [header]

theorem named (env : TypeNames) (d : Declaration) : NamedBlock (env.coreBody d) ↔ NamedBlock d := by
  unfold NamedBlock FrameBlock ProcedureBlock Declaration.words
  rw [header]

theorem without_procedure (env : TypeNames) (none_ : d.procedure = none) : env.coreBody d = d := by
  unfold TypeNames.coreBody
  simp only [Id.run,none_]
  split <;> rfl

end ViveProofs.CoreSyntax.File.Names
