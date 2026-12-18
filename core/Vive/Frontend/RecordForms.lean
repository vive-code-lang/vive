-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Linked
import Vive.Core.Result.Lists
import Vive.Core.IR.RecordForms

/-! Every record in a parsed module comes from a header and its
    declaration under the lexical type resolver. -/
namespace Vive.Frontend

open Vive.Core

def RecordSource.Issued (r : Record) :=
  ∃ path line raw resolve, RecordSource.header path line = .ok raw ∧ RecordSource.declaration resolve raw = .ok r

theorem vocabulary_issued (ran : vocabulary files = .ok scope) :
    ∀ r ∈ scope.records, RecordSource.Issued r := by
  unfold vocabulary at ran
  obtain ⟨aliases, _, ran⟩ := Vive.Core.Result.bind_ok ran
  obtain ⟨raw, source, ran⟩ := Vive.Core.Result.bind_ok ran
  obtain ⟨types, _, ran⟩ := Vive.Core.Result.bind_ok ran
  obtain ⟨⟨_, _⟩, made, ran⟩ := Vive.Core.Result.bind_ok ran
  repeat' obtain ⟨_, _, ran⟩ := Vive.Core.Result.bind_ok ran
  cases ran

  apply Result.forIn_inv made (fun s => ∀ item ∈ s.snd.toList, RecordSource.Issued item) (by simp)
  intro r used state action previous built
  dsimp only at built
  generalize state.fst.containsThenInsert r.name = step at built
  obtain ⟨present, next⟩ := step
  cases present
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at built
    obtain ⟨item, produced, eq⟩ := Vive.Core.Result.bind_ok built
    cases eq
    obtain ⟨file, _, _, parsed, hit⟩ := Result.flatMapM_produced source used
    obtain ⟨line, _, header⟩ := Result.mapM_produced parsed hit
    have issued : RecordSource.Issued item :=
      ⟨file.path, line, r, _, Result.of_mapError header, Result.of_mapError produced⟩
    simpa [List.forall_mem_append, -List.mem_append] using And.intro previous issued
  · cases built

theorem linked_issued (ran : parseLinked modules = .ok decls) :
    ∀ r ∈ decls.program.records, RecordSource.Issued r := by
  unfold parseLinked at ran
  obtain ⟨files, _, ran⟩ := Vive.Core.Result.bind_ok ran
  obtain ⟨scope, parsed, ran⟩ := Vive.Core.Result.bind_ok ran
  repeat' obtain ⟨_, _, ran⟩ := Vive.Core.Result.bind_ok ran
  cases ran
  exact vocabulary_issued parsed

theorem declarations_issued (done : declarations modules = .ok decls) :
    ∀ r ∈ decls.program.records, RecordSource.Issued r := by
  obtain ⟨_, _, parsed⟩ := Vive.Core.Result.bind_ok done
  exact linked_issued parsed

theorem package_issued (done : packageDeclarations modules imports = .ok (decls, headers)) :
    ∀ r ∈ decls.program.records, RecordSource.Issued r := by
  unfold packageDeclarations at done
  obtain ⟨_, _, done⟩ := Vive.Core.Result.bind_ok done
  obtain ⟨_, parsed, done⟩ := Vive.Core.Result.bind_ok done
  obtain ⟨_, _, eq⟩ := Vive.Core.Result.bind_ok done
  cases eq
  exact linked_issued parsed

private def HostHeader (r : RecordSource) : Prop :=
  r.isHostView = true → r.isHostOwned = false

private theorem hostHeader (ok : RecordSource.header origin line = .ok raw) : HostHeader raw := by
  unfold RecordSource.header at ok
  generalize Vive.Source.recordModifiers line.words = parts at ok
  obtain ⟨_, _, words⟩ := parts
  cases words with
  | nil => cases ok
  | cons kind tail =>
    cases tail with
    | nil => cases ok
    | cons name rest =>
      obtain ⟨⟨_, _⟩, _, ok⟩ := Vive.Core.Result.bind_ok ok
      dsimp only at ok
      split at ok <;> try contradiction
      split at ok <;> cases ok
      intro isHost
      change (kind == "host") = true at isHost
      cases eq_of_beq isHost
      change ("host" == "opaque") = false
      decide

private theorem reprAllowed (ok : RecordSource.attributes resolve raw members = .ok a)
    (repr : members.reprC) : raw.isHostOwned = false := by
  unfold RecordSource.attributes at ok
  cases owned : raw.isHostOwned
  · rfl
  · simp [owned,repr,throw,bind,Except.bind] at ok

private theorem recordForm (header : HostHeader raw) (ok : RecordSource.declaration resolve raw = .ok r) : Record.Form r := by
  unfold RecordSource.declaration at ok
  split at ok
  · unfold RecordSource.vtable at ok
    simp only [pure_bind] at ok
    split at ok
    · obtain ⟨_,_,ok⟩ := Result.bind_ok ok
      cases ok
      constructor <;> exact fun h => by contradiction
    · cases ok
  · obtain ⟨_,attrs,ok⟩ := Result.bind_ok ok
    split at ok
    · obtain ⟨_,_,ok⟩ := Result.bind_ok ok
      cases ok
      constructor <;> exact fun h => by contradiction
    · simp only [pure_bind] at ok
      obtain ⟨⟨_,_⟩,_,ok⟩ := Result.bind_ok ok
      cases ok
      exact ⟨fun _ => rfl,fun h => ⟨header h,rfl⟩,fun h => ⟨reprAllowed attrs h,rfl⟩⟩

theorem RecordSource.Issued.form (source : RecordSource.Issued r) : Record.Form r := by
  obtain ⟨_, _, _, _, header, built⟩ := source
  exact recordForm (hostHeader header) built

theorem declaration_forms (done : declarations modules = .ok decls) : RecordForms decls.program.records :=
  fun r hit => (declarations_issued done r hit).form

theorem package_forms (done : packageDeclarations modules imports = .ok (decls, headers)) :
    RecordForms decls.program.records :=
  fun r hit => (package_issued done r hit).form

end Vive.Frontend
