-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.KeyLower.Provenance
import ViveProofs.HostEntry.Typed

/-! The declaration producer distinguishes borrowed host products from
    opaque owners and variants by their source keywords. -/
namespace ViveProofs.HostEntry

open Vive.Core Vive.Frontend

private def HostHeader (r : RecordSource) : Prop :=
  r.isHostView = true → r.isHostOwned = false

private def HostProduct (r : Record) : Prop :=
  r.isHostView = true → r.isHostOwned = false ∧ r.cases.isEmpty = true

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

private theorem hostProduct (header : HostHeader raw) (ok : RecordSource.declaration resolve raw = .ok r) : HostProduct r := by
  unfold RecordSource.declaration at ok
  repeat' first
    | obtain ⟨_, _, ok⟩ := Vive.Core.Result.bind_ok ok
    | solve
      | cases ok
        first
        | exact fun h => ⟨header h, rfl⟩
        | simp [HostProduct]
    | split at ok
    | dsimp only at ok

private theorem okAt {r : Vive.Core.Result α} (done : problemAt loc r = .ok out) : r = .ok out := by
  cases r
  · cases done
  · exact done

private theorem recordHeaders {lines : List Line}
    (run : lines.mapM (fun ln => problemAt ln.location (RecordSource.header path ln)) = .ok rs) :
    ∀ r ∈ rs, HostHeader r := by
  induction lines generalizing rs with
  | nil => cases run; simp
  | cons line lines ih =>
    rw [List.mapM_cons] at run
    obtain ⟨first, one, run⟩ := Vive.Core.Result.bind_ok run
    obtain ⟨_, more, done⟩ := Vive.Core.Result.bind_ok run
    cases done
    exact List.forall_mem_cons.mpr ⟨hostHeader (okAt one), ih more⟩

private theorem fileHeaders {f : α → Vive.Core.Result (List RecordSource)} {xs : List α}
    (each : ∀ x ys, f x = .ok ys → ∀ r ∈ ys, HostHeader r)
    (run : xs.flatMapM f = .ok rs) : ∀ r ∈ rs, HostHeader r := by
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
    {begin_ final : HeaderState} (typed : ∀ r ∈ xs, HostHeader r) (made : forIn xs begin_ step = .ok final)
    (initial : ∀ r ∈ begin_.snd.toList, HostProduct r)
    (keep : ∀ r state action, HostHeader r → step r state = .ok action →
      ∃ name item, HostProduct item ∧ action = .yield ⟨name, state.snd.push item⟩) :
    ∀ r ∈ final.snd.toList, HostProduct r := by
  induction xs generalizing begin_ with
  | nil => cases made; exact initial
  | cons x xs ih =>
    rw [List.forIn_cons] at made
    obtain ⟨_, work, more⟩ := Vive.Core.Result.bind_ok made
    obtain ⟨_, _, good, rfl⟩ := keep _ _ _ (typed _ (.head _)) work
    apply ih (fun y h => typed y (.tail _ h)) more
    simpa using (List.forall_mem_append.mpr ⟨initial, List.forall_mem_cons.mpr ⟨good, by simp⟩⟩ : ∀ r ∈ begin_.snd.toList ++ [_], HostProduct r)

private theorem linkedProducts (ran : parseLinked modules = .ok decls) :
    ∀ r ∈ decls.program.records, HostProduct r := by
  unfold parseLinked at ran
  obtain ⟨_, _, ran⟩ := Vive.Core.Result.bind_ok ran
  obtain ⟨_, _, ran⟩ := Vive.Core.Result.bind_ok ran
  obtain ⟨files, _, ran⟩ := Vive.Core.Result.bind_ok ran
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
    exact ⟨next, item, hostProduct header (okAt produced), rfl⟩
  · cases built

/-- The `host` spelling issues a borrowed product. An opaque owner and a
variant have distinct header spellings and distinct declaration layouts. -/
theorem declarations_host_products (done : declarations modules = .ok decls) :
    HostProducts decls.program.records := by
  obtain ⟨_, _, parsed⟩ := Vive.Core.Result.bind_ok done
  exact linkedProducts parsed

theorem package_host_products (done : packageDeclarations modules imports = .ok (decls, headers)) :
    HostProducts decls.program.records := by
  unfold packageDeclarations at done
  obtain ⟨_, _, done⟩ := Vive.Core.Result.bind_ok done
  obtain ⟨_, _, done⟩ := Vive.Core.Result.bind_ok done
  obtain ⟨_, parsed, eq⟩ := Vive.Core.Result.bind_ok done
  cases eq
  exact linkedProducts parsed

theorem HostProducts.perm (forms : HostProducts rs) (same : List.Perm ts rs) : HostProducts ts :=
  fun r hit => forms r (same.subset hit)

theorem HostProducts.lowered (forms : HostProducts p.records) (lower : lowerKeys p name = .ok g) :
    HostProducts g.declineAssembly.records := by
  have retained := forms.perm (lowerKeys_records lower)
  unfold Checked.declineAssembly
  exact retained

/-- Ordinary admission returns the original nominal declarations ordered by
    dependency level, so it retains the source's classification of host views. -/
theorem module_products (done : Vive.Compiler.check modules = .ok p) : HostProducts p.records := by
  unfold Vive.Compiler.check at done
  obtain ⟨_, parsed, checked⟩ := Vive.Core.Result.bind_ok done
  exact (declarations_host_products parsed).perm (check_records checked)

theorem file_products (done : Vive.Compiler.fromFiles files = .ok p) : HostProducts p.records := by
  obtain ⟨_, _, checked⟩ := Vive.Core.Result.bind_ok done
  exact module_products checked

theorem source_products (done : Vive.Compiler.fromSource text = .ok p) : HostProducts p.records := by
  obtain ⟨_, _, checked⟩ := Vive.Core.Result.bind_ok done
  exact module_products checked

end ViveProofs.HostEntry
