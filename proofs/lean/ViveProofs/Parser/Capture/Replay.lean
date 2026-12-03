-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Capture.Graph

/-! Exact input dependence of a successful reconstruction. Replay
    produces the same graph precisely when the entry label, each
    visited alias and each published document agree. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface (ModuleCapture ModuleGraph UnitSource)
open Vive.Surface.ModuleGraph (restore)
open Vive.Surface.ModuleGraph.Traversal (ReadState)
open Std (HashMap)

structure Observes (c : ModuleCapture) (docs : Documents) (g : ModuleGraph) : Prop where
  paths : ∀ pair ∈ g.logicalFiles, (labels c)[pair.1]? = some pair.2
  text : ∀ u ∈ g.modules, docs[u.path]? = some u.source

theorem Provenance.observes (h : Provenance c docs g) : Observes c docs g :=
  ⟨fun _ mem => (h.links _ mem).1,fun _ mem => (h.origin _ mem).2.1⟩

theorem Provenance.entryLabel (files : Provenance c docs g) : g.modules[0]!.label = c.entry := by
  obtain ⟨u,hit,eq,_⟩ := files.entry
  obtain ⟨live,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  rwa [getElem!_pos g.modules 0 live]

private theorem Extends.observe (keep : Extends s t) (input : Observes c docs t.graph) : Observes c docs s.graph :=
  ⟨fun _ mem => input.paths _ (keep.files _ mem),fun _ mem => input.text _ (keep.units _ mem)⟩

private theorem Transition.transfer (move : Transition c docs s (.yield t)) (input : Observes other files t.graph) :
    Transition other files s (.yield t) := by
  cases move with
  | close at_ => exact .close at_
  | share at_ _ active old same => exact .share at_ (input.paths _ (Array.mem_push.mpr (.inr rfl))) active old same
  | open_ at_ _ active fresh _ load =>
    cases load with
    | parsed read ok new unique_ =>
      exact .open_ at_ (input.paths _ (Array.mem_push.mpr (.inr rfl))) active fresh
        (input.text _ (Array.mem_push.mpr (.inr rfl))) (.parsed read ok new unique_)

private theorem Reachable.transfer (h : Reachable c docs s) (entry : other.entry = c.entry)
    (observed : Observes other files s.graph) : Reachable other files s := by
  induction h with
  | root => rw [←entry]; exact .root
  | after prior move ih =>
    exact .after (ih ((move.preserves prior.index).observe observed)) (move.transfer observed)

theorem replay_iff (read : restore c docs = .ok g) :
    restore other files = .ok g ↔ other.entry = c.entry ∧ Observes other files g := by
  constructor
  · intro replay
    have checks := restore_provenance replay
    exact ⟨checks.entryLabel.symm.trans (restore_provenance read).entryLabel,checks.observes⟩
  · rintro ⟨entry,files⟩
    obtain ⟨s,prior,done,rfl⟩ := closure_iff.mp (restore_iff.mp read)
    exact restore_iff.mpr (closure_iff.mpr ⟨s,prior.transfer entry files,done,rfl⟩)

def documents (g : ModuleGraph) : Documents := .ofList (g.modules.toList.map fun u => (u.path,u.source))

private def Relates (m : Documents) (xs : List (String × String)) := ∀ pair ∈ xs, m[pair.1]? = some pair.2

private theorem inserted (consistent : Relates src xs) (expected : src[k]? = some v)
    (found : (k,v) ∈ xs ∨ (base : Documents)[k]? = some v) : (base.insertMany xs)[k]? = some v := by
  induction xs generalizing base with
  | nil => simpa using found
  | cons p ps ih =>
    obtain ⟨name,value⟩ := p
    rw [HashMap.insertMany_cons]
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp consistent
    apply ih tail
    by_cases eq : name = k
    · subst name
      have same : value = v := Option.some.inj (head.symm.trans expected)
      exact .inr (by simp [same])
    · simpa [HashMap.getElem?_insert,eq,Ne.symm eq] using found

private theorem copied (consistent : Relates src xs) (hit : pair ∈ xs) :
    (HashMap.ofList xs)[pair.1]? = some pair.2 := by
  obtain ⟨k,v⟩ := pair
  exact inserted (base := ∅) consistent (consistent _ hit) (.inl hit)

theorem Provenance.captured (h : Provenance c docs g) : Observes g.capture (documents g) g := by
  constructor
  · have actual : Relates (labels c) g.logicalFiles.toList :=
      fun pair mem => (h.links pair (Array.mem_toList.mp mem)).1
    exact fun pair mem => copied actual (Array.mem_toList.mpr mem)
  · have actual : Relates docs (g.modules.toList.map (fun u => (u.path,u.source))) := by
      intro p mem
      obtain ⟨u,member,rfl⟩ := List.mem_map.mp mem
      exact (h.origin u (Array.mem_toList.mp member)).2.1
    exact fun u mem => copied actual (List.mem_map.mpr ⟨u,Array.mem_toList.mpr mem,rfl⟩)

theorem recapture (read : restore c docs = .ok g) : restore g.capture (documents g) = .ok g :=
  (replay_iff read).mpr ⟨(restore_provenance read).entryLabel,(restore_provenance read).captured⟩

end ViveProofs.Parser.Capture
