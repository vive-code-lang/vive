-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.TypeNames
import ViveProofs.Diagnostics.Captured.Targets
import ViveProofs.CoreSyntax.Linked.Source

/-! The procedure identity behind a diagnostic before nominal and module-name substitution. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source (Declaration)
open Vive.Surface.Frame (TypeNames)

/-- Procedure names are obtained by parsing a declaration's name
    and its type parameters. A lexical rename explicitly saves the
    original name token before its type argument list. -/
inductive Spelling (token : String) : String → Prop where
  | typed (sig : ProcedureName) (read : CoreSyntax.Types.Declaration token sig) : Spelling token sig.name
  | renamed : Spelling token (Vive.Source.Targets.name token)

def Name (d : Declaration) (n : String) := ∃ p, d.procedure = some p ∧
  (d.sourceName? = some n ∨ (d.sourceName? = none ∧ Spelling p.name n))

theorem Name.ofSpelling (parsed : d.procedure = some p) (spelling : Spelling p.name n) :
    Name d (d.sourceName?.getD n) := by
  refine ⟨p,parsed,?_⟩
  cases d.sourceName?
  · exact .inr ⟨rfl,spelling⟩
  · exact .inl rfl

theorem Name.worker (source : CoreSyntax.Linked.Worker v m d p) : Name d p.sourceName := by
  obtain ⟨_,sig,kept,spelling⟩ := source.identity
  rw [kept.2.2.1]
  exact .ofSpelling sig (.typed _ spelling)

def SameName (old revised : Declaration) := ∀ {n}, Name revised n → Name old n

theorem SameName.read (meta : q.sourceName? = d.sourceName?) (parse : q.procedure = d.procedure) : SameName d q := by
  intro n h
  simp only [Name,meta,parse] at h
  exact h

theorem SameName.renamed (input : d.procedure = some p)
    (name : q.sourceName? = some (d.sourceName?.getD (Vive.Source.Targets.name p.name))) : SameName d q := by
  rintro n ⟨_,_,kept|⟨absent,_⟩⟩
  · rw [name] at kept
    rw [←Option.some.inj kept]
    exact .ofSpelling input .renamed
  · rw [name] at absent
    contradiction

private theorem projected (env : TypeNames) (d : Declaration) : SameName d (env.coreBody d) := by
  unfold TypeNames.coreBody
  dsimp only [Id.run,bind,pure,Id.instMonad]
  split
  · exact fun h => h
  · split <;> exact fun h => h

theorem SameName.nominal (env : TypeNames) (sig : d.procedure = some p) :
    SameName d (env.coreBody (env.declaration d)) := by
  intro n h
  have prior := projected env _ h
  unfold TypeNames.declaration at prior
  simp only [Id.run,sig,pure_bind] at prior
  split at prior
  · exact prior
  obtain ⟨_,read,spelling⟩ := prior
  cases Option.some.inj read
  exact ⟨p,sig,spelling⟩

end ViveProofs.Diagnostics.Captured
