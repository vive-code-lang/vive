-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Perform

/-! A forwarding task retains its token while the selected
    record callback routes the job to its own result slot. -/
namespace Vive.Core.Reference.Library.TaskPair.Cooperative

open Dialogue (Env Method Cell Cells Target Script Replies itemAt)
open Dialogue.Scheduled (Summary Route Needs calls prior return_)
open TaskGroup (Atomic atomic?)
open TaskGroup.Scheduled (Mark Publication)
open Interleaving.CallTree (Selection select?)
open Interleaving.Hosted (Driver)
open Cancellation (packed)
open TaskGroup.Lane (outcome)
open TaskGroup.Lane (arg)
open TaskGroup.Scheduled (signalled)
open Dialogue.Scheduled (call)
variable {q : CheckedProc} {d : Driver σ} {e : Env}
open Dialogue (Condition wordAt)
open Dialogue.Scheduled (summarize? terminal)
open TaskGroup.Lane (worked workArgs scalar)
variable {id_ w : UInt64}

def header : Cells := #[itemAt 0 0,itemAt 0 1,.vacant,.vacant]

def replies (ok : Bool) : Cells :=
  if ok then #[.vacant,itemAt 1 1,itemAt 0 1,.vacant] else #[.vacant,itemAt 1 1,.vacant,itemAt 0 2]

def forward (dst : Target) := Script.call dst #[itemAt 0 0,.vacant,.vacant] TaskGroup.Lane.work
  (.done true (replies true)) (.done false (replies false))

structure Primary (p : Checked) (q : CheckedProc) where
  target : Target
  child : Method p target
  local_ : child.proc.decl.nativeLeaf = none
  perform : Perform p child.proc
  plan : Summary observe p q header return_
  same : plan.route = .of (forward target)

def primary? (p : Checked) (q : CheckedProc) : Option (Primary p q) := do
  let name ← (Dialogue.callees p q).first? fun _ _ => true
  let child ← Dialogue.method? p name
  let worker ← perform? p child.proc
  let plan ← summarize? quiet (forward name).ports p q header (fun _ => terminal)
  if h : child.proc.decl.nativeLeaf.isNone ∧ plan.route = .of (forward name) then
    return ⟨name,child,by simpa using h.1,worker,plan,h.2⟩
  none

def initial (w id_ : UInt64) (policy : RunPolicy) := Env.initial (args (job w) id_) {} policy

private theorem payload (h : Prefix (worked ok v) out) :
    ((initial w id_ policy).bind out {}).slots (replies ok) = reply id_ ok v := by
  cases ok
  · change #[none,packed _,none,some (out[2]!.getD _)] = _
    rw [h.read 2 (by change 2<3; decide)]; rfl
  · change #[none,packed _,some (out[1]!.getD _),none] = _
    rw [h.read 1 (by change 1<3; decide)]; rfl

private theorem rule (s : Primary p q) :
    Needs (calls observe d p policy) (.of (forward s.target)) (initial w id_ policy)
      (fun xs tag slots => xs = [] ∧ tag = (w != 0) ∧ slots = reply id_ (w != 0) (job w)) := by
  intro xs tag out call_
  rw [call s.child s.local_] at call_
  obtain ⟨rfl,eq,seen⟩ := s.perform.exact (w := w) call_
  rw [←eq] at seen
  refine ⟨TaskGroup.Lane.workProfile seen,?_⟩
  cases tag <;> rw [←eq] <;> exact ⟨rfl,rfl,payload seen⟩

theorem Primary.run (s : Primary p q) (path : visit d p policy q (args (job w) id_) log tag slots) :
    log = [] ∧ tag = (w != 0) ∧ Prefix (reply id_ tag (job w)) slots := by
  have need := rule (d := d) (policy := policy) (id_ := id_) (w := w) s
  rw [←s.same] at need
  obtain ⟨_,_,_,_,rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,seen⟩ := s.plan.follows (e := initial w id_ policy) need path
  exact ⟨rfl,rfl,seen⟩

end Vive.Core.Reference.Library.TaskPair.Cooperative
