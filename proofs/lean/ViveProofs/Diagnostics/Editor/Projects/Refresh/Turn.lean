-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project
import ViveProofs.Diagnostics.Editor.Execution

/-! The possible outcomes of checking a package against the images of its declared dependencies and the active overlays. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Refresh
open Vive.Editor
open Returned

abbrev Overlay := Std.HashMap String String
abbrev Image := Except String PackageImage
abbrev Table := Std.HashMap String Image
abbrev Cache := MProd (Std.HashSet String) Table

def earlier (t : Table) (s : PackageInput) := t[s.request.identity]?.bind Except.toOption

def dependency (t : Table) (id : String) := t.getD id (.error ("missing package " ++ id))

def gather (t : Table) (s : PackageInput) := s.dependencies.mapM fun k => dependency t k

def skip (changed : Option String) (s : PackageInput) (cache : Cache) :=
  (earlier cache.2 s).any fun img =>
    changed.any (fun path => !img.docs.toList.any (·.2.path == path)) && !s.dependencies.any cache.1.contains

def update (s : PackageInput) (cache : Cache) (result : Image) : Cache :=
  ⟨cache.1.insert s.request.identity,cache.2.insert s.request.identity result⟩

inductive Review (texts : Overlay) (s : PackageInput) (t : Table) (u : IO.RealWorld) : Image → IO.RealWorld → Prop
  | blocked (failure : gather t s = .error msg) : Review texts s t u (.error msg) u
  | produced (supplied : gather t s = .ok deps) (source : Returned (Project.check s deps (earlier t s) texts) u img v) :
      Review texts s t u (.ok img) v
  | rejected (supplied : gather t s = .ok deps) (failure : State.Raised (Project.check s deps (earlier t s) texts) u error at_)
      (mapped : Returned (Project.locate s.request texts.keys deps error.toString) at_ msg v) :
      Review texts s t u (.error msg) v

inductive Change (texts : Overlay) (c : Option String) (s : PackageInput) (cache : Cache) (u : IO.RealWorld) : Cache → IO.RealWorld → Prop
  | retained (quiet : skip c s cache) : Change texts c s cache u cache u
  | inspected (due : ¬skip c s cache) (review : Review texts s cache.2 u result v) :
      Change texts c s cache u (update s cache result) v

inductive Sequence (texts : Overlay) (c : Option String) :
    List PackageInput → Cache → IO.RealWorld → Cache → IO.RealWorld → Prop
  | done : Sequence texts c [] s u s u
  | next (one : Change texts c p s u s' v) (more : Sequence texts c ps s' v t w) : Sequence texts c (p::ps) s u t w

def examined (test : IO α) (reason : IO.Error → IO String) : IO (Except String α) := do
  try pure (.ok (← test))
  catch e => pure (.error (← reason e))

theorem passed {op : IO α} (test : Returned op u val v) (reason) : Returned (examined op reason) u (.ok val) v := by
  change EStateM.tryCatch (EStateM.bind op _) _ u = _
  change op u = _ at test
  simp only [EStateM.tryCatch,EStateM.bind,test]
  rfl

theorem handled {op : IO α} (test : State.Raised op u err st) (reason : IO.Error → IO String) :
    examined op reason u = (reason err >>= fun s => pure (Except.error s)) st := by
  change EStateM.tryCatch (EStateM.bind op _) _ u = _
  change op u = _ at test
  simp only [EStateM.tryCatch,EStateM.bind,test]
  rfl

theorem attempt {spec : PackageInput} (input_ : gather tab spec = .ok deps) :
    Returned (examined (Project.check spec deps (earlier tab spec) texts)
        (fun e => Project.locate spec.request texts.keys deps e.toString)) u result v ↔ Review texts spec tab u result v := by
  constructor
  · intro read
    cases h : Project.check spec deps (earlier tab spec) texts u with
    | ok img t =>
      unfold Returned at read
      have gave := passed (op := Project.check spec deps (earlier tab spec) texts) h (fun e => Project.locate spec.request texts.keys deps e.toString)
      cases gave.symm.trans read
      exact .produced input_ h
    | error e t =>
      unfold Returned at read
      rw [handled h] at read
      obtain ⟨text,_,mapped,end_⟩ := then_.mp read
      obtain ⟨rfl,rfl⟩ := given.mp end_
      exact .rejected input_ h mapped
  · intro result
    cases result with
    | blocked h => cases input_.symm.trans h
    | produced h val =>
      cases Except.ok.inj (input_.symm.trans h)
      exact passed val _
    | rejected h fail loc =>
      cases Except.ok.inj (input_.symm.trans h)
      unfold Returned
      rw [handled fail]
      exact then_.mpr ⟨_,_,loc,rfl⟩

end Projects.Refresh

end ViveProofs.Diagnostics.Editor
