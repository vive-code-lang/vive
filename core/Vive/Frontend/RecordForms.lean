-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend
import Vive.Core.Result
import Vive.Core.IR.RecordForms

/-! Every record in a parsed module comes from a header and its
    declaration under the lexical type resolver. -/
namespace Vive.Frontend

open Vive.Core

private def Parsed (raw : RecordSource) := ∃ path line, RecordSource.header path line = .ok raw

def RecordSource.Issued (r : Record) :=
  ∃ path line raw resolve, RecordSource.header path line = .ok raw ∧ RecordSource.declaration resolve raw = .ok r

private theorem okAt {r : Vive.Core.Result α} (done : problemAt loc r = .ok out) : r = .ok out := by
  cases r
  · cases done
  · exact done

private theorem recordHeaders {lines : List Line}
    (run : lines.mapM (fun ln => problemAt ln.location (RecordSource.header path ln)) = .ok rs) :
    ∀ r ∈ rs, Parsed r := by
  induction lines generalizing rs with
  | nil => cases run; simp
  | cons line lines ih =>
    rw [List.mapM_cons] at run
    obtain ⟨first, one, run⟩ := Vive.Core.Result.bind_ok run
    obtain ⟨_, more, done⟩ := Vive.Core.Result.bind_ok run
    cases done
    exact List.forall_mem_cons.mpr ⟨⟨path, line, okAt one⟩, ih more⟩

private theorem fileHeaders {f : α → Vive.Core.Result (List RecordSource)} {xs : List α}
    (each : ∀ x ys, f x = .ok ys → ∀ r ∈ ys, Parsed r)
    (run : xs.flatMapM f = .ok rs) : ∀ r ∈ rs, Parsed r := by
  induction xs generalizing rs with
  | nil => cases run; simp
  | cons x xs ih =>
    rw [List.flatMapM_cons] at run
    obtain ⟨first, one, run⟩ := Vive.Core.Result.bind_ok run
    obtain ⟨_, more, done⟩ := Vive.Core.Result.bind_ok run
    cases done
    exact List.forall_mem_append.mpr ⟨each _ _ one, ih more⟩

private abbrev HeaderState := MProd (Std.HashSet String) (Array Record)

private theorem collected {xs : List RecordSource} {step : RecordSource → HeaderState → Vive.Core.Result (ForInStep HeaderState)}
    {begin_ final : HeaderState} (typed : ∀ r ∈ xs, Parsed r) (made : forIn xs begin_ step = .ok final)
    (initial : ∀ r ∈ begin_.snd.toList, RecordSource.Issued r)
    (keep : ∀ r state action, Parsed r → step r state = .ok action →
      ∃ name item, RecordSource.Issued item ∧ action = .yield ⟨name, state.snd.push item⟩) :
    ∀ r ∈ final.snd.toList, RecordSource.Issued r := by
  induction xs generalizing begin_ with
  | nil => cases made; exact initial
  | cons x xs ih =>
    rw [List.forIn_cons] at made
    obtain ⟨_, work, more⟩ := Vive.Core.Result.bind_ok made
    obtain ⟨_, _, good, rfl⟩ := keep _ _ _ (typed _ (.head _)) work
    apply ih (fun y h => typed y (.tail _ h)) more
    have all : ∀ r ∈ begin_.snd.toList ++ [_], RecordSource.Issued r :=
      List.forall_mem_append.mpr ⟨initial, List.forall_mem_cons.mpr ⟨good, by simp⟩⟩
    simpa using all

theorem vocabulary_issued (ran : vocabulary files = .ok scope) :
    ∀ r ∈ scope.records, RecordSource.Issued r := by
  unfold vocabulary at ran
  obtain ⟨aliases, _, ran⟩ := Vive.Core.Result.bind_ok ran
  obtain ⟨raw, source, ran⟩ := Vive.Core.Result.bind_ok ran
  have good := fileHeaders (fun _ _ one => recordHeaders one) source
  obtain ⟨types, _, ran⟩ := Vive.Core.Result.bind_ok ran
  obtain ⟨⟨_, _⟩, made, ran⟩ := Vive.Core.Result.bind_ok ran
  repeat' obtain ⟨_, _, ran⟩ := Vive.Core.Result.bind_ok ran
  cases ran

  apply collected good made (by simp)
  intro r state action header built
  dsimp only at built
  generalize state.fst.containsThenInsert r.name = step at built
  obtain ⟨present, next⟩ := step
  cases present
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at built
    obtain ⟨item, produced, eq⟩ := Vive.Core.Result.bind_ok built
    cases eq
    obtain ⟨path, line, source⟩ := header
    exact ⟨next, item, ⟨path, line, r, _, source, okAt produced⟩, rfl⟩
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
  obtain ⟨_, _, done⟩ := Vive.Core.Result.bind_ok done
  obtain ⟨_, parsed, eq⟩ := Vive.Core.Result.bind_ok done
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
      obtain ⟨_, _, ok⟩ := Vive.Core.Result.bind_ok ok
      split at ok <;> cases ok
      intro isHost
      change (kind == "host") = true at isHost
      cases eq_of_beq isHost
      change ("host" == "opaque") = false
      decide

private theorem recordForm (header : HostHeader raw) (ok : RecordSource.declaration resolve raw = .ok r) : Record.Form r := by
  unfold RecordSource.declaration at ok
  simp only [pure_bind] at ok
  split at ok
  · split at ok
    · obtain ⟨_, _, ok⟩ := Result.bind_ok ok
      cases ok
      constructor <;> exact fun h => by contradiction
    · cases ok
  · generalize Vive.Source.recordMembers raw.fields = members at ok
    by_cases valid : (raw.isHostView || raw.isHostOwned || raw.isVariant) &&
        (members.reprC || members.alignment.isSome || members.allocator.isSome)
    · rw [if_pos valid] at ok
      cases ok
    · rw [if_neg valid] at ok
      have extract : members.reprC → raw.isHostOwned = false := by
        intro repr
        simp [repr] at valid
        exact valid.1.2
      repeat' first
        | obtain ⟨_, _, ok⟩ := Result.bind_ok ok
        | solve
          | cases ok
            constructor <;> first
              | exact fun _ => rfl
              | exact fun h => ⟨header h, rfl⟩
              | exact fun h => ⟨extract h, rfl⟩
              | exact fun h => by contradiction
        | split at ok
        | dsimp only at ok

theorem RecordSource.Issued.form (source : RecordSource.Issued r) : Record.Form r := by
  obtain ⟨_, _, _, _, header, built⟩ := source
  exact recordForm (hostHeader header) built

theorem declaration_forms (done : declarations modules = .ok decls) : RecordForms decls.program.records :=
  fun r hit => (declarations_issued done r hit).form

theorem package_forms (done : packageDeclarations modules imports = .ok (decls, headers)) :
    RecordForms decls.program.records :=
  fun r hit => (package_issued done r hit).form

end Vive.Frontend
