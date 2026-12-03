-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Launch
import ViveProofs.Concurrency.Blocking.Requests

/-! # Simulating a single provider reply

    The contract for the wait network concerns the actor that
    issued this request. Successful creation supplies the named
    handle, and the observed status corresponds to a permitted
    protocol transition. Suspension preserves the resource state.
    A relation ties those resources to the actual host state. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Handles Execution)
open Progress (Resources)

abbrev Relation (σ : Type) := σ → Resources → Prop

variable {contracts : Effects.Control.Contracts}
variable {σ : Type} {p : Checked} {cert : Effects.Control.Certificate p name contracts} {a : Activation} {rel : Relation σ}

def Consistent (status : Effects.Control.Thread → Proc → Effects.Provider → Bool → Reference.Slots → Prop)
    (cert : Effects.Control.Certificate p name contracts) (env : Handles) (R : Relation σ) (who : Actor)
    (call : Hosted.Request p a) (before : σ) (answer : External.Answer) (after : σ) :=
  ∀ {state thread contract}, Progress.History (Effects.Control.network p cert.proc contracts) state →
    state.actors.lookup who = some (.run thread) →
    Effects.Control.Tracks env thread (entered call).frame (entered call).stack →
    contracts call.callee.decl = some contract → R before state.resources →
    match answer with
    | none => R after state.resources
    | some out => ∃ resources, R after resources ∧ status thread call.callee.decl contract out.ok out.slots ∧
        Effects.Control.Honors call.callee.decl contract who state.resources resources thread out.ok

abbrev Agrees (cert : Effects.Control.Certificate p name contracts) (env : Handles) (R : Relation σ) (who : Actor)
    (call : Hosted.Request p a) (before : σ) (answer : External.Answer) (after : σ) :=
  Consistent (Effects.Control.Supplies contracts env) cert env R who call before answer after

def Follows (cert : Effects.Control.Certificate p name contracts) (env : Handles) (R : Relation σ) (who : Actor)
    (v : State) (result : Task) (after : σ) :=
  ∃ r, R after r ∧ Moves cert env who v r result

private def received (call : Hosted.Request p a) (out : Reference.Effect) : Live :=
  ⟨⟨call.callee,if out.ok then 2 else 3,out.slots⟩,(entered call).stack⟩

private theorem published (h : Execution cert env s v) (req : Hosted.Request p a) (body : Body p a)
    (cur : v.actors.lookup who = some (.run (entered req))) (hit : s.actors.lookup who = some (.run thread))
    (contract : contracts req.callee.decl = some c) (frame : Reference.Provider.Contract shape req.callee.decl req.actual m out)
    (fresh : Effects.Control.Supplies contracts env thread req.callee.decl c out.ok out.slots)
    (allowed : Effects.Control.Honors req.callee.decl c who v.resources resources thread out.ok) :
    ∃ w, Execution cert env w (Progress.update {v with resources} who (.run (received req out))) := by
  obtain ⟨staged,_,same⟩ := frame.frame
  rw [same] at fresh
  obtain ⟨w,next⟩ := h.reply cur hit (callee req) (native req) contract (.inr ⟨rfl,body.callback req⟩) fresh allowed
  refine ⟨w,?_⟩
  unfold received
  rw [same]
  exact next

private theorem left (h : Execution cert env s v) (req : Hosted.Request p a)
    (cur : v.actors.lookup who = some (.run (received req out))) (contract : contracts req.callee.decl = some c) :
    ∃ w, Execution cert env w (Progress.update v who (.run (live (req.resume out)))) :=
  h.exit (ok := out.ok) cur (callee req) (native req) contract rfl out.mem

theorem exchange (h : Execution cert env s v) (map : Aligned who (.active a) v) (body : Body p a)
    (related : rel before v.resources) (req : Hosted.Request p a) (agrees : Agrees cert env rel who req before val after)
    (valid : (External.describe req world).valid p val) :
    Follows cert env rel who v (External.resume a world req.xs req.parents req.yes req.no val).1 after := by
  have start := map.running
  obtain ⟨_,begin⟩ := enter h start body req
  have at_ := Actors.updated start (.run (entered req))
  obtain ⟨c,typed⟩ := promised req begin at_
  obtain ⟨_,pick,tracked⟩ := begin.active at_
  have ans := agrees begin.history pick tracked typed (by rw [begin.resources]; exact related)
  rw [begin.resources] at ans
  cases val with
  | none => exact ⟨_,ans,same h map⟩
  | some out =>
    obtain ⟨res,host,fresh,allowed⟩ := ans
    obtain ⟨_,reply⟩ := published begin req body at_ pick typed (valid _ rfl) fresh allowed
    have last := Actors.updated at_ (.run (received req out))
    obtain ⟨w,ends⟩ := left reply req last typed
    have patch := map.edit (.run (live (req.resume out))) (Leaf.active (a := req.resume out)) rfl
    exact ⟨res,host,w,_,ends,rfl,patch.actors (by simp [Progress.update,Actors.replace])⟩

end ViveProofs.Concurrency.Blocking
