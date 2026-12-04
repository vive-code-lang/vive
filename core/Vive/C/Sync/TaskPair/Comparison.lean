-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Generated.Public
import Vive.C.Sync.TaskPair.Generated.Jobs
import Vive.C.Sync.TaskPair.Typed.Behavior
import Vive.C.Sync.TaskPair.Typed.Jobs

/-! Select one configuration for the reachable typed graph and its emitted C module. Both certificates use this configuration and the same initial word, allocation reply and handle table. Their observable behaviors agree over all launch choices and schedules, including the count and order of the polls. -/
namespace Vive.C.Sync.TaskPair

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Runtime (Installed driver State)
open Core.Reference Interleaving
open Source (Ref)
open Typed (Plan)
variable {p : Core.Checked} {name : String} {q : Core.CheckedProc} {c : Config} {h : State} {lib : Installed text} {e : Runtime.Choices}

def suggest (p : Core.Checked) (q : Core.CheckedProc) : Option Config := do
  let [bias] := q.code.toList.filterMap (fun op => match op with | .step (.bin .add _ _ (.lit v)) .. => some v | _ => none) | none
  let [(error,ok)] := p.procs.filterMap (fun r =>
    match r.code.toList.filterMap (fun op => match op with | .step (.set _ (.lit v)) .. => some v | _ => none) with
    | [a,b] => some (a,b)
    | _ => none) | none
  return ⟨bias,error,ok⟩

structure Selected (p : Core.Checked) (q : Core.CheckedProc) (name : String) (c : Config) where
  proc : Ref p
  named : proc.val = name
  found : proc.body = q
  plan : Plan proc c

def select (at_ : p.findProc? name = some q) (c : Config) : Core.Result (Selected p q name c) := do
  let r : Ref p := ⟨name,by simp only [at_,Option.isSome_some]⟩
  return ⟨r,rfl,Option.some.inj (r.found.symm.trans at_),←Typed.certify r c⟩

def Selected.needed (s : Selected p q name c) := (Typed.needed (Typed.begin_ true (s.plan true).fork)).length

variable (s : Selected p q name c) (lib_ : Installed text) (free : Fresh h.words (Source.choice e h 0))
include s lib_ free

theorem Selected.source : Typed.Behavior lib_ e p q cfg banks w h n val xs k ↔ Observed c n (Source.choice e h 0) h.words val xs k := by
  have iff_ := s.plan.observations (lib := lib_) (cfg := cfg) (banks := banks) (w := w) (arg := n) (val := val) (xs := xs) (t' := k) rfl free
  rw [s.found] at iff_; exact iff_

theorem Selected.worker (pl : Generated.Plan (program u) sym c) :
    Typed.Behavior lib_ e p q cfg banks w h n val xs k ↔ Generated.Returned (program u) sym text n (Source.choice e h 0) h.words val xs k :=
  (s.source lib_ free).trans (pl.observations lib_.atom free).symm

theorem Selected.equivalent (img : Generated.Image u entry sym c) :
    Typed.Behavior lib_ e p q cfg banks w h n val xs k ↔ Generated.Behavior u entry text old n (Source.choice e h 0) h.words val xs k :=
  (s.source lib_ free).trans (img.behaviors lib_.atom free).symm

theorem Selected.fair (order : Source.Fair clk) :
    ∃ len go i, Typed.ResultAt lib_ e p q cfg pol banks w h (Segments.span clk 0 len) admit n
      (c.answer n (Source.choice e h 0) go) (history n (Source.choice e h 0) go i) := by
  obtain ⟨len,go,i,ans⟩ := s.plan.fair (cfg := cfg) (pol := pol) (banks := banks) (w := w) (admit := admit) (arg := n) lib_ rfl free order
  rw [s.found] at ans; exact ⟨len,go,i,ans⟩

theorem Selected.criterion : Typed.Returns lib_ e p q cfg pol banks w h admit n clk ↔ Typed.Timely s.plan lib_ e cfg pol banks w h admit n clk := by
  have iff_ := s.plan.criterion (cfg := cfg) (pol := pol) (banks := banks) (w := w) (admit := admit) (arg := n) (clk := clk) lib_ rfl free
  rw [s.found] at iff_; exact iff_

end Vive.C.Sync.TaskPair
