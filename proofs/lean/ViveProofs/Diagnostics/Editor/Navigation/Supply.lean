-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Image
import ViveProofs.Diagnostics.Editor.Navigation.Delivered
import ViveProofs.Diagnostics.Editor.Navigation.Issued

/-! All checked editor uses resolve to a binder of a selected worker in the exact ordinary, mixed or package frontend. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Returned
open Vive.Surface (ModuleGraph CheckedFunction)
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

abbrev Overlay := Std.HashMap String String

def load (d : Document) (tab : Overlay) := ModuleGraph.load d.path (some d.map.source) tab

/-- The particular checked worker providing this entry in the client
    index. A package chooses an admitted member of the owning image;
    a direct source uses a frontend for its loaded graph. -/
inductive Supplies (d : Document) (tab : Overlay) (s : Server) (u v : IO.RealWorld) (fn : CheckedFunction) : Prop
  | project (owner : s.project = some project) (spec : pkg ∈ project.packages)
      (image : project.images[pkg.request.identity]? = some (.ok img)) (received : img.admitted = some a)
      (owns : img.docs.toList.any (·.2.path == d.path)) (src : a.sources.index? = some info)
      (member : fn ∈ info.functions) (path : Nonempty (AuthoredFile pkg img d info fn.path))
  | scalar (loaded : Returned (load d tab) u g t) (plain : g.frames.isEmpty)
      (accepted : Returned (Vive.Surface.Program.ofGraph g {providers := s.provider.toList}) t prog v) (selected : owned prog fn)
  | mixed (loaded : Returned (load d tab) u g t) (mixed : ¬g.frames.isEmpty)
      (source : Vive.Source.frameGraph g = .ok (file,entry,some f)) (selected : owned (program f) fn)

/-- Every indexed variable has an identified checked function and its
    precise typed binding at that source position, through all readers. -/
theorem supplied (run : Returned (validate d tab s) u i v) (hit : lookup p sym i) :
    ∃ fn, Supplies d tab s u v fn ∧ Nonempty (Bound d fn p sym) := by
  unfold validate at run
  simp only [bind_pure,proceed] at run
  rcases caught run with run | ⟨_,_,run⟩
  · split at run
    · rename_i idx read
      cases (given.mp run).1
      obtain ⟨project,owner,read⟩ := Option.bind_eq_some.mp read
      obtain ⟨_,pkg,_,_,img,ok,owns,_,src,fn,mem,path,b⟩ := package read hit
      exact ⟨fn,.project owner pkg img ok owns src mem path,b⟩
    · split at run
      · obtain ⟨graph,t,modules,run⟩ := then_.mp run
        split at run
        · rename_i plain
          obtain ⟨_,admit,fn,member,b⟩ := producer run hit
          exact ⟨fn,.scalar modules plain admit member,b⟩
        · rename_i frames
          obtain ⟨_,_,_,_,same,source,fn,member,b⟩ := Navigation.physical run hit
          cases Option.some.inj same
          exact ⟨fn,.mixed modules frames source member,b⟩
      · obtain ⟨_,_,_,_,bad,_⟩ := Navigation.physical run hit
        cases bad
  · cases (given.mp run).1
    simp [lookup] at hit

structure Target (file : OpenFile) (pos : Pos) (sym : Symbol) where
  issuance : Issued file.index.doc.path file
  fn : CheckedFunction
  supply : Supplies file.index.doc issuance.snapshot.texts issuance.reviewer issuance.start issuance.stop fn
  binding : Bound file.index.doc fn pos sym

theorem protected_target (cert : Protected inv file.index.doc.path file) (hit : lookup p sym file.index) :
    ∃ dest : Target file p sym, inv dest.issuance.reviewer.project := by
  obtain ⟨i,ok⟩ := cert
  obtain ⟨fn,supply,⟨b⟩⟩ := supplied i.run hit
  exact ⟨⟨i,fn,supply,b⟩,ok⟩

theorem checked (event : State.Session out s) (who : Requested s args file pos) (hit : lookup p sym file.index) :
    Nonempty (Target file p sym) := by
  obtain ⟨i⟩ := requested_index event who
  obtain ⟨dest,_⟩ := protected_target (inv := fun _ => True) ⟨i,True.intro⟩ hit
  exact ⟨dest⟩

open Lean (toJson)
open State (Observed)

theorem Target.sent (seen : Observed input out x) (msg : x.message = .request rid method params)
    (who : Requested x.server (toJson params) file pos) (picked : Selection file.index pos sym r)
    (dest : Target file picked.source.area.start sym) : Returned
      (State.answer out rid (toJson (file.index.doc.atToken dest.binding.token))) x.received () x.sent := by
  have raw := written seen msg who picked
  rw [dest.binding.target] at raw
  exact raw

theorem checked_definition (seen : Observed input out x) (msg : x.message = .request rid method params)
    (who : Requested x.server (toJson params) file pos) (picked : Selection file.index pos sym r)
    (tracked : (file.index.uses[picked.source.area.start]?).isSome) :
    ∃ dest : Target file picked.source.area.start sym, Returned
      (State.answer out rid (toJson (file.index.doc.atToken dest.binding.token))) x.received () x.sent := by
  obtain ⟨dest⟩ := checked seen.session who (picked.typed tracked).1
  exact ⟨dest,dest.sent seen msg who picked⟩


end Navigation

end ViveProofs.Diagnostics.Editor
