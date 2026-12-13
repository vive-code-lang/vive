-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Shared.History
import Vive.Core.Reference.Interleaving.Hosted
import Vive.Core.Reference.Interleaving.Receipts

namespace Vive.Core.Reference.Provider.Shared
open Interleaving FrameOccupancy

structure Law (p : Checked) (driver : Hosted.Driver σ) (bank : σ → Bank) : Prop where
  wait : ∀ d args m host after, driver d args m host = .ok (none,after) → bank after = bank host
  transfer : ∀ d args m host out after, Composition.Inputs p.records d args →
    driver d args m host = .ok (some out,after) → accepts d args out (bank host) (bank after)

section
open Interleaving.Hosted

def posted {r : Request p a} (port : Port r.callee.decl) (key : UInt64) (out : Effect) : Posting :=
  let i := r.xs[port.position]!
  ⟨key,port.role,port.element,a.frame.slots[i]!, (r.resume out).frame.slots[i]!⟩

/-- The host and the resumed worker observe exactly the same transfer.
    Argument positioning and uniqueness are supplied by the scheduler's
    certificate. In particular, a descriptor cannot be overwritten by a
    repeated actual or by restoration of a byte parent. -/
theorem agrees {r : Request p a} (port : Port r.callee.decl) (key : UInt64)
    (receipt : Receipt driver r m host out final) :
    posted port key out = port.post key r.actual out.slots := by
  let j := port.position
  let i := r.xs[j]!
  have start := (receipt.exchange port.formal port.typed).1
  have atBuf := List.getElem?_eq_some_iff.mp port.formal
  obtain ⟨inside,eq⟩ := atBuf
  have routed := r.routed.2.2 ⟨j,inside⟩ (by simp [j,eq,port.typed])
  have bound : j < r.xs.length := r.routed.1.symm ▸ inside
  have arg : r.xs[j]? = some i := by simp [i,bound]
  have last := (Analysis.ListCounts.Last.of_once routed.1 arg).2
  have returned : (r.resume out).frame.slots[i]! = out.slots[j]! := by
    rw [CallInventory.value_eq_join,Request.resume]
    simp only
    rw [resume_whole r.prepared arg last (r.bounds i (List.mem_of_getElem? arg)) routed.2]
    rfl
  dsimp only [posted, Port.post]
  rw [start, returned]

end

/-- Read both sides from the executing worker. No host value is
    substituted for the post-call contents of the worker's register. -/
def observation (r : Hosted.Request p a) (out : Effect) : Option Posting := do
  guard out.ok
  let port ← port? r.callee.decl
  return posted port (← port.key? r.actual out) out

private theorem source_typed {r : Hosted.Request p a} (port : Port r.callee.decl) (id : UInt64) :
    ∀ key, ∀ x ∈ (port.post id r.actual result).sentAt key, Typed p.records x := by
  intro key x item
  by_cases same : id = key
  rotate_left
  · simp [Posting.sentAt,Port.post,same] at item
  cases value : r.actual[port.position]! <;> simp [Posting.sentAt,Port.post,same,value] at item
  subst x
  have live := r.typed.present _ _ port.formal
  rw [← CallInventory.value_eq_join,value] at live
  obtain ⟨v,got,shape⟩ := r.typed.stored _ _ port.formal live.symm
  rw [value] at got
  cases Option.some.inj got
  simpa [Typed,stored,port.typed] using shape

theorem receipt {r : Hosted.Request p a} (handled : Hosted.Receipt driver r m host out after)
    (law : Law p driver bank) :
    Ledger p.records (bank host) (observation r out).toList (bank after) := by
  have raw := law.transfer _ _ _ _ _ _ r.typed handled.reply
  unfold accepts at raw
  cases ok : out.ok
  · simp [ok] at raw
    rw [raw]
    simpa [observation,ok] using Ledger.empty (records := p.records) (b := bank host)
  cases port : port? r.callee.decl
  · simp [ok,port] at raw
    rw [raw]
    simpa [observation,ok,port] using Ledger.empty (records := p.records) (b := bank host)
  · rename_i slot
    simp only [ok,if_true,port] at raw
    obtain ⟨id,key,move⟩ := raw
    simp [observation,ok,port,key,agrees slot id handled]
    exact .exchange move (source_typed slot id) .empty

/-- Project the selected leaf, however deeply it sits in the join tree. -/
inductive Recorded {driver : Hosted.Driver σ} {p : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} :
    {t : Scheduler.Task} → {w : Scheduler.World} → {host : σ} →
    {u : Scheduler.Task} → {v : Scheduler.World} → {next : σ} →
    Hosted.Event driver p cfg policy t w host u v next → List Posting → Prop where
  | ordinary : Recorded (.ordinary step action) []
  | wait : Recorded (.wait r waiting) []
  | call {w : Scheduler.World} {r : Hosted.Request p a} (given : Hosted.Receipt driver r w.memory host out next) :
      Recorded (.call given) (observation r out).toList
  | left (sub : Recorded change ps) : Recorded (.left change) ps
  | right (sub : Recorded change ps) : Recorded (.right change) ps

private theorem measured (event : Hosted.Event driver p cfg policy t w host u v next) :
    ∃ ps, Recorded event ps := by
  induction event with
  | ordinary step action => exact ⟨[],Recorded.ordinary (step := step) (action := action)⟩
  | wait r waiting => exact ⟨[],Recorded.wait (r := r) (waiting := waiting)⟩
  | call h => exact ⟨_,.call h⟩
  | left _ ih => obtain ⟨ps,log⟩ := ih; exact ⟨ps,.left log⟩
  | right _ ih => obtain ⟨ps,log⟩ := ih; exact ⟨ps,.right log⟩

theorem Recorded.ledger {event : Hosted.Event driver p cfg policy t w host u v next}
    (seen : Recorded event ps) (law : Law p driver bank) :
    Ledger p.records (bank host) ps (bank next) := by
  induction seen with
  | ordinary => exact .empty
  | @wait _ _ _ _ _ waiting => rw [law.wait _ _ _ _ _ waiting]; exact .empty
  | call given => exact receipt given law
  | left _ ih | right _ ih => exact ih

inductive Transcript {driver : Hosted.Driver σ} {p : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} :
    {t : Scheduler.Task} → {w : Scheduler.World} → {host : σ} →
    {u : Scheduler.Task} → {v : Scheduler.World} → {next : σ} →
    Hosted.Trace driver p cfg policy t w host u v next → List Posting → Prop where
  | empty : Transcript .empty []
  | step (first : Recorded event ps) (later : Transcript path qs) :
      Transcript (.step event path) (ps ++ qs)

theorem transcript (trace : Hosted.Trace driver p cfg policy t w host u v next) :
    ∃ entries, Transcript trace entries := by
  induction trace with
  | empty => exact ⟨[],.empty⟩
  | step event _ ih =>
    obtain ⟨_,first⟩ := measured event
    obtain ⟨_,later⟩ := ih
    exact ⟨_,.step first later⟩

theorem Transcript.ledger {trace : Hosted.Trace driver p cfg policy t w host u v next}
    (log : Transcript trace entries) (law : Law p driver bank) :
    Ledger p.records (bank host) entries (bank next) := by
  induction log with
  | empty => exact .empty
  | step first _ ih => exact (first.ledger law).append ih

/-- Every successful prefix of the real hosted scheduler has a
    transcript of physical transfers. Every such transcript balances
    per handle, including while other workers are suspended. -/
theorem scheduled {cert : Hosted.Certificate source p name}
    (input : Composition.Inputs p.records cert.proc.decl args)
    (host : Hosted.Respondent p cert.frame.names driver) (law : Law p driver bank)
    (ran : Hosted.run driver p cfg policy (Interleaving.Execution.start cert.proc args banks)
      (w,start) ticks admit = .ok (t,v,next)) :
    Hosted.Inventory source p cert.proc args t ∧
    ∃ trace : Hosted.Trace driver p cfg policy (Interleaving.Execution.start cert.proc args banks) w start t v next,
      (∃ records, Transcript trace records) ∧
      ∀ records, Transcript trace records → Ledger p.records (bank start) records (bank next) := by
  obtain ⟨frames,path⟩ := Hosted.prefixes input host ran
  exact ⟨frames.inventory,path,transcript path,fun _ h => h.ledger law⟩

end Vive.Core.Reference.Provider.Shared
