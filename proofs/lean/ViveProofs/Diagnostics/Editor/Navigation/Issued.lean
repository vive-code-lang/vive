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

private theorem checked {s : Server} (was : s.docs[k]? = some f) (h : reviewed s p f g) : Nonempty (Issued k g) := by
  obtain ⟨mid,u,v,_,aligned,idx,w,diag,valid,_,rfl⟩ := h
  have kept := State.validation valid
  refine ⟨⟨s,mid,u,w,?_,aligned,?_⟩⟩
  · rw [State.active was]
    simp only [buffer,Broadcast.replaceIndex,kept]
  · change Returned (validate idx.doc s.texts mid) u idx w
    rwa [kept]

def Known (s : Server) := ∀ (key : String) (f : OpenFile), s.docs[key]? = some f → Nonempty (Issued key f)

private def Earlier (s : Server) (c : Option String) :=
  ∀ (k : String) f, s.docs[k]? = some f → ¬affected c k f → Nonempty (Issued k f)

private theorem refreshed {s : Server} (ok : Earlier s c) (run : Returned (s.refresh out c) u next v) : Known next := by
  intro k f read
  obtain ⟨r⟩ := round run
  obtain ⟨g,prev,_⟩ := Broadcast.lookup r.buffers read
  obtain ⟨f',hit,each⟩ := r.owner prev
  cases Option.some.inj (hit.symm.trans read)
  unfold outcome at each
  split at each
  · exact checked prev each
  · rename_i stable
    cases each
    exact ok _ _ prev stable

private theorem inserted_before (h : Known s) : Earlier (put s key f) (some key) := by
  intro k g hit quiet
  by_cases eq : key = k
  · simp [eq,affected] at quiet
  · exact h k g (by simpa [put,Std.HashMap.getElem?_insert,eq] using hit)

private theorem erased_before (h : Known s) : Earlier {s with docs := s.docs.erase key} (some key) := by
  intro k g hit quiet
  by_cases eq : key = k
  · simp [eq,affected] at quiet
  · exact h k g (by simpa [Std.HashMap.getElem?_erase,eq] using hit)

private theorem notify (h : Known s) (run : Returned (s.notify out tag params) u next v) : Known next := by
  unfold Server.notify at run
  split at run
  · obtain ⟨arg,_,run⟩ := Returned.before.mp run
    dsimp only at run
    split at run
    · obtain ⟨_,_,_,run⟩ := then_.mp run
      exact refreshed (inserted_before h) run
    · cases (given.mp run).1;exact h
  · obtain ⟨_,_,run⟩ := Returned.before.mp run
    obtain ⟨_,_,run⟩ := Returned.before.mp run
    exact refreshed (inserted_before h) run
  · obtain ⟨_,_,run⟩ := Returned.before.mp run
    obtain ⟨_,_,run⟩ := Returned.before.mp run
    exact refreshed (erased_before h) run
  · exact refreshed (fun k f read _ => h k f read) run
  · exact refreshed (fun k f read _ => h k f read) run
  · cases (given.mp run).1;exact h

theorem issued (t : Session out s) : Known s := by
  induction t with
  | start => simp [Known,State.fresh]
  | after _ run ih => exact notify ih run

theorem requested_index (t : Session out s) (who : Requested s params f p) : Nonempty (Issued f.index.doc.path f) :=
  issued t _ _ (t.selected who.live).2.1


end Navigation

end ViveProofs.Diagnostics.Editor
