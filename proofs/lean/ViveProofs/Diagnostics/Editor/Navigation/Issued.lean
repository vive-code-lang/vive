-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Definition
import ViveProofs.Diagnostics.Editor.Broadcast.Origin

/-! Every open index in an actual session was produced by validation of the same client version and source text. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open State (Session buffer put)
open Returned
open Broadcast (affected reviewed outcome round)

structure Issued (key : String) (file : OpenFile) where
  snapshot : Server
  reviewer : Server
  start : IO.RealWorld
  stop : IO.RealWorld
  owner : State.current snapshot key = some (buffer file)
  buffers : State.current reviewer = State.current snapshot
  run : Returned (validate file.index.doc snapshot.texts reviewer) start file.index stop

theorem Issued.text (i : Issued key file) : i.snapshot.texts[key]? = some file.index.doc.map.source := by
  rw [State.overlay,i.owner]
  rfl

def Protected (inv : Option Project → Prop) (k : String) (file : OpenFile) :=
  ∃ i : Issued k file, inv i.reviewer.project

def Indexed (inv : Option Project → Prop) (s : Server) :=
  ∀ (k : String) (f : OpenFile), s.docs[k]? = some f → Protected inv k f

/-- An invariant of the loaded project also holds in every earlier
    review that supplied a currently open index. -/
structure Tracks (inv : Option Project → Prop) (s : Server) : Prop where
  project : inv s.project
  indexed : Indexed inv s

def Stable (inv : Option Project → Prop) :=
  ∀ (prior : Option Project) texts path u p v, inv prior → Returned (prior.mapM (·.refresh texts path)) u p v → inv p

private theorem checked {s : Server} (was : s.docs[k]? = some f) (h : reviewed s p f g) (ok : inv p) : Protected inv k g := by
  obtain ⟨mid,u,v,project,aligned,idx,w,diag,valid,_,rfl⟩ := h
  have kept := State.validation valid
  refine ⟨⟨s,mid,u,w,?_,aligned,?_⟩,?_⟩
  · rw [State.active was]
    simp only [buffer,Broadcast.replaceIndex,kept]
  · change Returned (validate idx.doc s.texts mid) u idx w
    rwa [kept]
  · change inv mid.project
    rwa [project]

private def Earlier (inv : Option Project → Prop) (s : Server) (c : Option String) :=
  ∀ (k : String) f, s.docs[k]? = some f → ¬affected c k f → Protected inv k f

private theorem refreshed {s : Server} (rule : Stable inv) (ok : Earlier inv s c)
    (run : Returned (s.refresh out c) u next v) (project : inv s.project) : Tracks inv next := by
  obtain ⟨r⟩ := round run
  have good : inv next.project := by rw [r.projected]; exact rule _ _ _ _ _ _ project r.read
  refine ⟨good,?_⟩
  intro k f read
  obtain ⟨g,prev,_⟩ := Broadcast.lookup r.buffers read
  obtain ⟨f',hit,each⟩ := r.owner prev
  cases Option.some.inj (hit.symm.trans read)
  unfold outcome at each
  split at each
  · exact checked prev each good
  · rename_i stable
    cases each
    exact ok _ _ prev stable

private theorem inserted_before (h : Indexed inv s) : Earlier inv (put s key f) (some key) := by
  intro k g hit quiet
  by_cases eq : key = k
  · simp [eq,affected] at quiet
  · exact h k g (by simpa [put,Std.HashMap.getElem?_insert,eq] using hit)

private theorem erased_before (h : Indexed inv s) : Earlier inv {s with docs := s.docs.erase key} (some key) := by
  intro k g hit quiet
  by_cases eq : key = k
  · simp [eq,affected] at quiet
  · exact h k g (by simpa [Std.HashMap.getElem?_erase,eq] using hit)

theorem Tracks.notify (h : Tracks inv s) (rule : Stable inv) (run : Returned (s.notify out tag params) u next v) : Tracks inv next := by
  unfold Server.notify at run
  split at run
  · obtain ⟨arg,_,run⟩ := Returned.before.mp run
    dsimp only at run
    split at run
    · obtain ⟨_,_,_,run⟩ := then_.mp run
      exact refreshed rule (inserted_before h.indexed) run h.project
    · cases (given.mp run).1;exact h
  · obtain ⟨_,_,run⟩ := Returned.before.mp run
    obtain ⟨_,_,run⟩ := Returned.before.mp run
    exact refreshed rule (inserted_before h.indexed) run h.project
  · obtain ⟨_,_,run⟩ := Returned.before.mp run
    obtain ⟨_,_,run⟩ := Returned.before.mp run
    exact refreshed rule (erased_before h.indexed) run h.project
  · exact refreshed rule (fun k f read _ => h.indexed k f read) run h.project
  · exact refreshed rule (fun k f read _ => h.indexed k f read) run h.project
  · cases (given.mp run).1;exact h

theorem Tracks.start (ok : inv initial_) : Tracks inv (State.fresh provider initial_) :=
  ⟨ok,by simp [Indexed,State.fresh]⟩

theorem Tracks.index (inv_ : Tracks inv s) (t : Session out s) (who : Requested s params f p) :
    Protected inv f.index.doc.path f := inv_.indexed _ _ (t.selected who.live).2.1

def Known (s : Server) := ∀ (key : String) (f : OpenFile), s.docs[key]? = some f → Nonempty (Issued key f)

theorem issued (t : Session out s) : Known s := by
  have all : Tracks (fun _ => True) s := by
    induction t with
    | start => exact .start True.intro
    | after _ run ih => exact ih.notify (by simp [Stable]) run
  intro k f hit
  obtain ⟨i,_⟩ := all.indexed k f hit
  exact ⟨i⟩

theorem requested_index (t : Session out s) (who : Requested s params f p) : Nonempty (Issued f.index.doc.path f) :=
  issued t _ _ (t.selected who.live).2.1


end Navigation

end ViveProofs.Diagnostics.Editor
