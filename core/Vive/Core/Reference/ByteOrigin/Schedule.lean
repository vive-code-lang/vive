-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Running

namespace Vive.Core.Reference.ByteOrigin
open Interleaving
open Hosted (run)
open FrameOccupancy.Composition (Inputs)
open OctetLifetime (stock store)
variable [Measure] {p : Checked} {q : CheckedProc} {args : Slots}

private theorem Running.schedule (plan : Plan p) (state : Running p outside post base t w.memory)
    (now : Hosted.Forest src p names policy q args t) (control : Hosted.Control p names)
    (answers : Hosted.Respondent p names driver)
    (ran : run driver p cfg policy t (w,host) ticks admit = .ok (u,v,next)) :
    Seen p u ∧ Running p outside post base u v.memory := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact ⟨typed (now.visits control),state⟩
  | cons tick tail ih =>
    obtain ⟨⟨_,_,_⟩,one,rest⟩ := Result.bind_ok ran
    obtain ⟨forest,event⟩ := now.step control answers one
    exact ih (state.event plan event (now.visits control)) forest rest

private theorem Running.afterFault (state : Running p outside post base (.active a) w.memory)
    (done : Hosted.Terminal p policy a w t v) : Seen p t ∧ Running p outside post base t v.memory := by
  obtain ⟨_,_,inv⟩ := state
  cases done
  refine ⟨?_,_,.fault,inv.preserve (.ofRegions rfl rfl)⟩
  intro path a at_
  cases path with
  | nil => contradiction
  | cons bit _ => cases bit <;> contradiction

private theorem Running.prefixes {c : Hosted.Unwind src p name}
    (plan : Plan p) (state : Running p outside post base t w.memory)
    (tr : Hosted.Unwind.Prefix c args driver cfg policy t w s u v next) :
    Seen p u ∧ Running p outside post base u v.memory := by
  induction tr with
  | done now => exact ⟨typed (now.visits c.control),state⟩
  | fault _ clean => exact state.afterFault clean
  | step live ev _ ih => exact ih (state.event plan ev (live.visits c.control))

private theorem Running.initial (plan : Plan p) (found : p.findProc? name = some q)
    (size : args.size = q.decl.args.length) (backing : Backing p args m (stride p q)) (packed : (store m).Packed) :
    Running p (stock m) (Summary p q args) (stock m) (Execution.start q args banks) m :=
  .activated (.initial plan found size backing packed)

def Snapshot (p : Checked) (q : CheckedProc) (args : Slots) (initial : Memory) (task : Scheduler.Task) (now : Memory) :=
  Seen p task ∧ Running p (stock initial) (Summary p q args) (stock initial) task now

theorem Plan.ordinary (plan : Plan p) (cert : Hosted.Certificate src p name)
    (shape : Inputs p.records cert.proc.decl args) (backing : Backing p args w.memory (stride p cert.proc)) (packed : (store w.memory).Packed)
    (host : Hosted.Respondent p cert.frame.names driver)
    (ran : run driver p cfg policy (Execution.start cert.proc args banks) (w,s) ticks admit = .ok (t,v,next)) :
    Snapshot p cert.proc args w.memory t v.memory := by
  have input : Hosted.Began src p cert.frame.names cert.proc args :=
    ⟨⟨name,cert.frame.root,cert.resolved,⟨cert.frame⟩⟩,cert.ordinary,shape⟩
  exact (Running.initial plan cert.resolved shape.arity backing packed).schedule plan (.active input ⟨_,.root,.entry⟩) cert.control host ran

theorem Plan.unwind (plan : Plan p) (cert : Hosted.Unwind src p name)
    (shape : Inputs p.records cert.proc.decl args) (backing : Backing p args w.memory (stride p cert.proc)) (packed : (store w.memory).Packed)
    (host : Hosted.Respondent p cert.frame.names driver)
    (ran : run driver p cfg policy (Execution.start cert.proc args banks) (w,s) ticks admit = .ok (t,v,next)) :
    Snapshot p cert.proc args w.memory t v.memory :=
  (Running.initial plan cert.resolved shape.arity backing packed).prefixes plan (cert.prefixes shape host ran)

theorem Snapshot.spans (state : Snapshot p q args m task n) (site : Hosted.focus path task = some a) : Spans p a.frame n := by
  obtain ⟨_,_,_,frame⟩ := state.2.focus (other := OctetLifetime.Counts.empty) site
  exact frame.spans (state.1 _ _ site)

theorem Snapshot.reads (state : Snapshot p q args m task n) (site : Hosted.focus path task = some a) : Reads a.frame n :=
  (state.spans site).reads

theorem Snapshot.prepared {j : Nat} (state : Snapshot p q args m task n) (selected : Hosted.focus path task = some a)
    (ins : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts ids ws) y f))
    (call : prepareCall a.frame.slots ids ws = .ok (some (actual,parents))) (read : Present actual[j]! v) :
    valid n v := by
  obtain ⟨_,_,_,frame⟩ := state.2.focus (other := OctetLifetime.Counts.empty) selected
  exact frame.call (state.1 _ _ selected) ins call read

theorem Snapshot.transferred {j : Nat} (state : Snapshot p q args m task n) (selected : Hosted.focus path task = some a)
    (ins : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts ids ws) y f))
    (child : Machine.findProc p name = .ok callee) (call : prepareCall a.frame.slots ids ws = .ok (some (actual,parents))) (read : Present actual[j]! v) :
    valid n (span p callee j v) := by
  obtain ⟨_,_,_,frame⟩ := state.2.focus (other := OctetLifetime.Counts.empty) selected
  exact frame.transferred (state.1 _ _ selected) ins child call read

theorem Snapshot.restored (initial : (store m).Packed)
    (state : Snapshot p q args m (.returned (.returned tag slots) held rows) n) :
    Summary p q args slots ∧ OctetLifetime.Restored m n :=
  ⟨state.2.done.1,state.2.done.2.finished initial⟩

theorem Snapshot.outcome (state : Snapshot p q args m (.returned stop held rows) n) :
    OctetLifetime.Outcome (Summary p q args) (stock m) n stop := by
  cases stop with
  | returned => exact state.2.done
  | fault =>
    obtain ⟨_, _, inv⟩ := state.2
    exact ⟨_, inv⟩

end Vive.Core.Reference.ByteOrigin
