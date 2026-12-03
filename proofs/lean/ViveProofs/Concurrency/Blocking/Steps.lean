-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Activation

/-! # One scheduled turn refines the effect network

    A selected actor is named by its full path. Dispatch creates
    child cursors and collection removes them. A completed native
    invocation corresponds to entry, reply and return in the model. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Execution)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms)
open Routing (clean)

variable {contracts : Effects.Control.Contracts}
variable {σ : Type} {p : Checked} {cert : Effects.Control.Certificate p name contracts} {driver : Hosted.Driver σ} {rel : Relation σ}

private theorem collecting (model : Execution cert env s state) (map : Aligned who (.joining a f cut l r) state)
    (holds : p.procedure a.frame.proc.decl.name = .ok a.frame.proc) (left : clean l) (right : clean r)
    (related : rel host state.resources) (done : ∀ side, turn i l r ≠ .child side)
    (ran : Hosted.step driver p cfg policy i (w,host) (.joining a f cut l r) admit = .ok (next,v,after)) :
    Follows cert env rel who state next after := by
  induction l using forms <;> induction r using forms
  all_goals first
    | exact (done _ rfl).elim
    | exact left.elim
    | exact right.elim
    | obtain ⟨_,_,finish⟩ := Result.bind_ok ran
      cases finish
      exact ⟨_,related,collect model map holds rfl⟩

theorem turn_step (model : Execution cert env s state) (map : Aligned who t state)
    (codes : Bodies p t) (safe : phase t = .live → clean t)
    (related : rel host state.resources) (allowed : OnCall (contract cert env rel) driver who i t w host)
    (take : Hosted.step driver p cfg policy i (w,host) t admit = .ok (next,v,after)) :
    Follows cert env rel who state next after := by
  induction t generalizing who next i with
  | active a => exact active model map codes related allowed take
  | returned => cases take; exact ⟨_,related,same model map⟩
  | joining a f cut l r il ir =>
    obtain ⟨lc,rc,held⟩ := codes
    obtain ⟨ls,rs⟩ := safe rfl
    by_cases hit : ∃ side, turn i l r = .child side
    · obtain ⟨side,picked⟩ := hit
      cases side
      · obtain ⟨_,rfl,ran⟩ := Routing.moved ⟨a,f,cut,.left,r⟩ picked take
        obtain ⟨res,env,sw,sv,run,kept,patch⟩ := il (map.child true) lc (fun _ => ls) (allowed.left picked) ran
        exact ⟨res,env,sw,sv,run,kept,Patch.child true map patch⟩
      · obtain ⟨_,rfl,ran⟩ := Routing.moved ⟨a,f,cut,.right,l⟩ picked take
        obtain ⟨res,env,sw,sv,run,kept,patch⟩ := ir (map.child false) rc (fun _ => rs) (allowed.right picked) ran
        exact ⟨res,env,sw,sv,run,kept,Patch.child false map patch⟩
    · exact collecting model map held ls rs related (fun side eq => hit ⟨side,eq⟩) take

end ViveProofs.Concurrency.Blocking
