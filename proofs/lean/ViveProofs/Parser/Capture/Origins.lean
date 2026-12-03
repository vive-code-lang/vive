-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Capture.Index

/-! Every published unit identifies the exact supplied document and
    its parser result, including the optional frame companion. A
    later unit cannot overwrite the companion of an earlier one. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface (ModuleCapture UnitSource readGraphUnit)
open Vive.Surface.ModuleGraph.Traversal (ReadState initial Step)
open Std (HashMap)

def First (c : ModuleCapture) (units : Array UnitSource) := ∃ u, units[0]? = some u ∧ u.label = c.entry

private theorem root_step (h : Transition c docs (initial c.entry) (.yield t)) : First c t.units := by
  cases h with
  | close at_ => simp [initial] at at_
  | share _ _ _ indexed => simp [initial] at indexed
  | open_ at_ _ _ _ _ load =>
    cases load
    simp [initial] at at_
    simp [First,ReadState.publish,ReadState.track,initial,at_.1.1]

private theorem First.push (h : First c units) : First c (units.push u) := by
  obtain ⟨v,at_,eq⟩ := h
  have live := (Array.getElem?_eq_some_iff.mp at_).1
  exact ⟨v,by rw [Array.getElem?_push,if_neg (show 0 ≠ units.size by omega),at_],eq⟩

private theorem First.extend (h : First c s.units) (move : Transition c docs s (.yield t)) : First c t.units := by
  cases move with
  | close | share => exact h
  | open_ _ _ _ _ _ load => cases load; exact h.push

theorem Reachable.first (h : Reachable c docs s) : s = initial c.entry ∨ First c s.units := by
  induction h with
  | root => exact .inl rfl
  | after _ move ih =>
    right
    rcases ih with rfl | h
    · exact root_step move
    · exact h.extend move

theorem Reachable.rootUnit (h : Reachable c docs s) (done : s.pending = []) :
    ∃ u, s.units[0]? = some u ∧ u.label = c.entry ∧ s.graph.root = u.parsed.name.text := by
  rcases h.first with rfl | ⟨u,at_,name⟩
  · cases done
  obtain ⟨live,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
  exact ⟨_,at_,name,by simp [ReadState.graph,getElem!_pos s.units 0 live]⟩

abbrev Frames := HashMap String Vive.Surface.Frame.Pending

def Origin (c : ModuleCapture) (docs : Documents) (frames : Frames) (u : UnitSource) :=
  (labels c)[u.label]? = some u.path ∧ docs[u.path]? = some u.source ∧
    readGraphUnit u.label u.source u.path = .ok (u.parsed,frames[u.parsed.name.text]?)

theorem Index.created (idx : Index s) (fresh : ¬s.byName.contains u.parsed.name.text) :
    (s.publish u frame disk todo).frames[u.parsed.name.text]? = frame := by
  cases frame <;> simp [ReadState.publish,idx.noFrame fresh]

theorem Index.kept (idx : Index s) (fresh : ¬s.byName.contains u.parsed.name.text) (old : v ∈ s.units) :
    (s.publish u frame disk todo).frames[v.parsed.name.text]? = s.frames[v.parsed.name.text]? := by
  have neq : u.parsed.name.text ≠ v.parsed.name.text := fun eq => fresh (eq.symm ▸ idx.contains old)
  cases frame <;> simp [ReadState.publish,HashMap.getElem?_insert,neq]

def Supplied (c : ModuleCapture) (docs : Documents) (s : ReadState) :=
  ∀ u ∈ s.units, Origin c docs s.frames u

theorem Supplied.publish (h : Supplied c docs s) (resolved : (labels c)[u.label]? = some u.path)
    (text : docs[u.path]? = some u.source) (idx : Index s) (fresh : ¬s.byName.contains u.parsed.name.text)
    (read : readGraphUnit u.label u.source u.path = .ok (u.parsed,frame)) :
    Supplied c docs (s.publish u frame original todo) := by
  intro v mem
  rcases Array.mem_push.mp mem with old | eq
  · unfold Origin
    rw [idx.kept fresh old]
    exact h v old
  · subst v
    exact ⟨resolved,text,by rwa [idx.created fresh]⟩

theorem Reachable.supplied (h : Reachable c docs s) : Supplied c docs s := by
  induction h with
  | root => simp [Supplied,initial]
  | after before move ih =>
    cases move with
    | close | share => exact ih
    | open_ _ resolved _ _ text load =>
      cases load with
      | parsed read _ fresh =>
        exact Supplied.publish (s := _) (u := ⟨_,_,_,_⟩) ih resolved text before.index.track fresh read

def Link (c : ModuleCapture) (units : Array UnitSource) (file : String × String) :=
  (labels c)[file.1]? = some file.2 ∧ ∃ u ∈ units, u.path = file.2

def Links (c : ModuleCapture) (s : ReadState) :=
  (∀ file ∈ s.fileNames, Link c s.units file) ∧ (∀ u ∈ s.units, (u.label,u.path) ∈ s.fileNames)

theorem Reachable.links (h : Reachable c docs s) : Links c s := by
  induction h with
  | root => simp [Links,initial]
  | after before move ih =>
    cases move with
    | close => exact ih
    | share _ resolved _ exists_ =>
      refine ⟨?_,fun u mem => Array.mem_push.mpr (.inl (ih.2 u mem))⟩
      intro file mem
      rcases Array.mem_push.mp mem with old | rfl
      · exact ih.1 file old
      · exact ⟨resolved,_,before.index.source exists_⟩
    | open_ _ resolved _ _ text load =>
      cases load
      constructor
      · intro file mem
        rcases Array.mem_push.mp mem with old | rfl
        · obtain ⟨path,u,mem,name⟩ := ih.1 file old
          exact ⟨path,u,Array.mem_push.mpr (.inl mem),name⟩
        · exact ⟨resolved,_,Array.mem_push.mpr (.inr rfl),rfl⟩
      · intro u mem
        rcases Array.mem_push.mp mem with old | rfl
        · exact Array.mem_push.mpr (.inl (ih.2 u old))
        · exact Array.mem_push.mpr (.inr rfl)

theorem Reachable.disk (h : Reachable c docs s) : s.disk = ∅ := by
  induction h with
  | root => rfl
  | after _ move ih =>
    cases move with
    | close | share => exact ih
    | open_ _ _ _ _ _ load => cases load; exact ih

end ViveProofs.Parser.Capture
