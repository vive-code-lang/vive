-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Capture.Documents

/-! The events of a captured import traversal. Each opening resolves a
    label, rules out an active path, then reuses a completed document
    or loads a fresh one. Closing removes the path from the active set. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface (ModuleCapture)
open Vive.Surface.ModuleGraph.Traversal (ReadState captured readUnit)
open Declarations (except_bind_ok)

inductive Transition (c : ModuleCapture) (docs : Documents) (s : ReadState) : ForInStep ReadState → Prop
  | finish (empty : s.pending = []) : Transition c docs s (.done s)
  | close (at_ : s.pending = .closeFile path :: rest) : Transition c docs s (.yield (s.complete path rest))
  | share (at_ : s.pending = .openFile label fromFile site expected :: rest)
      (resolved : (labels c)[label]? = some path) (inactive : ¬s.active.contains path)
      (existing : s.byPath[path]? = some i) (compatible : Matches expected s.units[i]!.parsed.name.text) :
      Transition c docs s (.yield (s.track label path rest))
  | open_ (at_ : s.pending = .openFile label fromFile site expected :: rest)
      (resolved : (labels c)[label]? = some path) (inactive : ¬s.active.contains path)
      (fresh : s.byPath[path]? = none) (source : docs[path]? = some text)
      (load : Loaded (s.track label path rest) label path text expected out) :
      Transition c docs s (.yield out)

theorem transition_of (h : Vive.Surface.ModuleGraph.Traversal.advance (captured c docs) s = .ok r) :
    Transition c docs s r := by
  unfold Vive.Surface.ModuleGraph.Traversal.advance at h
  split at h
  · cases h; exact .finish (by assumption)
  · cases h; exact .close (by assumption)
  · rename_i label fromFile site expected rest at_
    obtain ⟨file,rs,h⟩ := (except_bind_ok _ _).mp h
    obtain ⟨p,resolved,rfl⟩ := Option.map_eq_some.mp (resolve_iff.mp rs)
    by_cases active : s.active.contains p
    · simp [active] at h; cases h
    simp only [if_neg active,pure_bind] at h
    cases old : s.byPath[p]? with
    | some i =>
      simp only [old] at h
      split at h
      · cases h
      · rename_i name
        cases h
        exact .share at_ resolved active old (matches_iff.mp name)
    | none =>
      simp only [old] at h
      obtain ⟨⟨doc,original⟩,read,h⟩ := (except_bind_ok _ _).mp h
      obtain ⟨source,eq⟩ := read_iff.mp read
      cases eq
      split at h
      · rename_i unit load
        cases h
        exact .open_ at_ resolved active old source (readUnit_iff.mp load)
      · cases h

theorem Transition.exec (h : Transition c docs s r) :
    Vive.Surface.ModuleGraph.Traversal.advance (captured c docs) s = .ok r := by
  unfold Vive.Surface.ModuleGraph.Traversal.advance
  cases h with
  | finish at_ | close at_ => rw [at_]; rfl
  | share at_ resolved inactive old name =>
    simp only [at_,except_bind_ok,resolve_iff,resolved,Option.map,Option.some.injEq,exists_eq_left',if_neg inactive,old,
      if_neg (matches_iff.mpr name),pure_bind]
    rfl
  | @open_ rest label fromFile site expected path text out at_ resolved inactive old source load =>
    simp only [at_,except_bind_ok,resolve_iff,resolved,Option.map,Option.some.injEq,exists_eq_left',if_neg inactive,old,pure_bind]
    refine ⟨⟨_,none⟩,read_iff.mpr ⟨source,rfl⟩,?_⟩
    simp only [captured, (readUnit_iff (site := site) (fromFile := fromFile)).mpr load]
    rfl

theorem transition_iff : Vive.Surface.ModuleGraph.Traversal.advance (captured c docs) s = .ok r ↔ Transition c docs s r :=
  ⟨transition_of,Transition.exec⟩

end ViveProofs.Parser.Capture
