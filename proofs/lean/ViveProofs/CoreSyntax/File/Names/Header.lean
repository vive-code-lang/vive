-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Names.Initial
import ViveProofs.CoreSyntax.Delimiter

/-! A nominal substitution of a procedure signature rewrites its
    slots after the entry delimiter. The declaration kind and its body
    survive this substitution. -/
namespace ViveProofs.CoreSyntax.File.Names
open Vive.Source
open Vive.Surface.Frame (TypeNames)

private def rename (f : String → String) (ws : List String) :=
  let before := fun w => w != "in" && w != "("
  ws.takeWhile before ++ (ws.dropWhile before).map f

private theorem carries (ws : List String) (kw : headOf ws = some k) :
    ∃ tail, ws = k::tail ∨ ws = "private"::k::tail ∨ ws = "policy"::k::tail := by
  unfold headOf at kw
  split at kw <;> obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp kw <;> exact ⟨tail,by simp_all⟩

private theorem lead (kw : headOf ws = some k) (ok : k ∈ ["proc","method","foreign","asm"]) :
    headOf (rename f ws) = some k := by
  obtain ⟨tail,here⟩ := carries ws kw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases here with rfl | rfl | rfl <;> rcases ok with rfl | rfl | rfl | rfl <;> simp [rename,headOf]

theorem signatureTag (env : TypeNames) (sig : d.procedure = some p) (kw : d.words.head? = some k)
    (ok : k ∈ ["proc","method","foreign","asm"]) : (env.declaration d).words.head? = some k := by
  unfold TypeNames.declaration
  simp only [Id.run,sig,span_eq,pure_bind]
  split
  · exact kw
  · exact lead kw ok

theorem kind (env : TypeNames) (sig : d.procedure = some p) (kw : d.words.head? = some k)
    (ok : k ∈ ["proc","method","foreign"]) : (env.declaration d).words.head? = some k :=
  signatureTag env sig kw (List.mem_append_left ["asm"] ok)

theorem append_rows (env : TypeNames) (sig : d.procedure = some p) (rows : Array Line) :
    env.declaration {d with body := rows} = {env.declaration d with body := rows} := by
  unfold TypeNames.declaration
  simp only [Id.run,sig,span_eq,pure_bind]
  split
  · rw [←sig]; rfl
  · rfl

theorem extends_body (env : TypeNames) (sig : d.procedure = some p) :
    env.declaration (extended d line) = extended (env.declaration d) line := by
  unfold TypeNames.declaration extended
  simp only [Id.run,sig,span_eq,pure_bind]
  split
  · rw [←sig]; rfl
  · rfl

theorem body (env : TypeNames) (sig : d.procedure = some p) : (env.declaration d).body = d.body := by
  unfold TypeNames.declaration
  simp only [Id.run,sig,span_eq,pure_bind]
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
